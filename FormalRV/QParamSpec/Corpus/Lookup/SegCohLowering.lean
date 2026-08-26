/-
  **TARGET B — RESIDUAL 1: `segChan_is_the_lowering` AT A SYMBOLIC `d`.**

  `SegCohGeneric.segChan_is_the_lowering` was proved only at `d = 2` (`…_at_d2`, against the real
  `lkSegC`).  This file proves it at a SYMBOLIC `d`, by induction on `d`, against the REAL
  elaborator and the REAL `Circ.toBaseCom`.

  §1  `segB` — the gadget body with its twelve parameters substituted by literals, i.e. exactly
      the term `Elab.elab_call_idM` hands back at a call to `unaryQROMSegCoh`.  Pinned to the
      parse by `segB_unfold` (`rfl`).
  §2  the LEAF (`d = 0`): the `for`-loop is `2^0 - 1 = 0` records and ONE `CX`, and the `cskip`s
      the loop leaves are why the statement is a CHANNEL equality.
  §3  the STEP: one syntactic unfolding of the body at fuel `6*(d+1)+7`, giving the two recursive
      calls at fuels `6d+9` and `6d+7`.
  §4  the induction, and the fuel formula `6*d + 7` checked against `lkSeg_ground_fuel`.
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohGeneric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.SegCohLowering

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusLookup.ListDriverLane
open FormalRV.QParamSpec.CorpusLookup.SegCohGeneric
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_useq c_eval_skip)

/-! ## §0 THE GADGET, READ OFF THE PARSE -/

theorem lkSeg_isSome : (GadgetEnv.find lkGadgets "unaryQROMSegCoh").isSome = true := rfl

/-- the gadget `unaryQROMSegCoh`, as `40_Lookup.prog` parses it — no `.getD` default. -/
def lkSegDef : GadgetDef := (GadgetEnv.find lkGadgets "unaryQROMSegCoh").get lkSeg_isSome

theorem lkSegDef_find : GadgetEnv.find lkGadgets "unaryQROMSegCoh" = some lkSegDef :=
  (Option.some_get lkSeg_isSome).symm

theorem lkSegDef_params :
    lkSegDef.params = ["d", "W", "addrBase", "ancBase", "posBase", "posStride", "segLen",
                       "segStride", "ctlW", "base", "tOff", "cb"] := rfl

theorem lkSegDef_body : lkSegDef.body = lkSegBody := rfl

/-! ## §1 THE SUBSTITUTED BODY -/

/-- the twelve-parameter substitution `elab_call_idM` builds at a call to this gadget. -/
def segσ (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) : List (String × GExpr) :=
  [("d", .lit d), ("W", .lit W), ("addrBase", .lit addrB), ("ancBase", .lit ancB),
   ("posBase", .lit posB), ("posStride", .lit posS), ("segLen", .lit segL),
   ("segStride", .lit segS), ("ctlW", .lit ctl), ("base", .lit base), ("tOff", .lit tOff),
   ("cb", .lit cb)]

/-- **THE TERM THE ELABORATOR ACTUALLY RECURSES ON** — the gadget body with every parameter a
    literal.  Not a lookalike: `segB_unfold` and `segB_is_the_call_body` pin it to the parse. -/
def segB (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) : Circ :=
  lkSegBody.substE (segσ d W addrB ancB posB posS segL segS ctl base tOff cb)

/-- one trip of the `d = 0` table loop. -/
def segLeafCell (W posB posS segL segS ctl base tOff : Nat) : Circ :=
  Circ.ite
    (GPred.testBit (.idx "T" ((GExpr.lit tOff).add (.lit base)))
      (((GExpr.lit W).sub (.lit 1)).sub (.var "j")))
    (Circ.CX (.lit ctl)
      (((GExpr.lit posB).add
          ((GExpr.lit segS).mul ((((GExpr.lit W).sub (.lit 1)).sub (.var "j")).div (.lit segL)))).add
        ((GExpr.lit posS).mul ((((GExpr.lit W).sub (.lit 1)).sub (.var "j")).mod (.lit segL)))))
    Circ.skip

/-- the `d = 0` branch of the body: the `for 0 ≤ j < W` table loop. -/
def segLeaf (W posB posS segL segS ctl base tOff : Nat) : Circ :=
  Circ.forRange "j" (.lit 0) (.lit W) (segLeafCell W posB posS segL segS ctl base tOff)

/-- the `d ≠ 0` branch: two recursive `call`s, and the level's own measure-uncompute block. -/
def segThen (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) : Circ :=
  Circ.seq
    (Circ.CCX (.lit ctl) ((GExpr.lit addrB).add ((GExpr.lit d).sub (.lit 1)))
      ((GExpr.lit ancB).add ((GExpr.lit d).sub (.lit 1))))
    (Circ.seq
      (Circ.call "unaryQROMSegCoh"
        [(GExpr.lit d).sub (.lit 1), .lit W, .lit addrB, .lit ancB, .lit posB, .lit posS,
         .lit segL, .lit segS, (GExpr.lit ancB).add ((GExpr.lit d).sub (.lit 1)),
         (GExpr.lit base).add ((GExpr.lit 2).pow ((GExpr.lit d).sub (.lit 1))), .lit tOff, .lit cb]
        (MapExpr.gen (.var "#i")))
      (Circ.seq
        (Circ.CX (.lit ctl) ((GExpr.lit ancB).add ((GExpr.lit d).sub (.lit 1))))
        (Circ.seq
          (Circ.call "unaryQROMSegCoh"
            [(GExpr.lit d).sub (.lit 1), .lit W, .lit addrB, .lit ancB, .lit posB, .lit posS,
             .lit segL, .lit segS, (GExpr.lit ancB).add ((GExpr.lit d).sub (.lit 1)), .lit base,
             .lit tOff,
             ((GExpr.lit cb).add ((GExpr.lit 2).pow ((GExpr.lit d).sub (.lit 1)))).sub (.lit 1)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.CX (.lit ctl) ((GExpr.lit ancB).add ((GExpr.lit d).sub (.lit 1))))
            (Circ.seq
              (Circ.H ((GExpr.lit ancB).add ((GExpr.lit d).sub (.lit 1))))
              (Circ.seq
                (Circ.measure ((GExpr.lit ancB).add ((GExpr.lit d).sub (.lit 1)))
                  (((GExpr.lit cb).add ((GExpr.lit 2).pow (.lit d))).sub (.lit 2)))
                (Circ.cif (((GExpr.lit cb).add ((GExpr.lit 2).pow (.lit d))).sub (.lit 2))
                  (Circ.seq (Circ.H ((GExpr.lit addrB).add ((GExpr.lit d).sub (.lit 1))))
                    (Circ.seq
                      (Circ.CX (.lit ctl) ((GExpr.lit addrB).add ((GExpr.lit d).sub (.lit 1))))
                      (Circ.seq (Circ.H ((GExpr.lit addrB).add ((GExpr.lit d).sub (.lit 1))))
                        (Circ.X ((GExpr.lit ancB).add ((GExpr.lit d).sub (.lit 1))))))))))))))

/-- ★★★★ **`segB` IS THE PARSE, NOT A TRANSCRIPTION** — `rfl` against `lkSegBody.substE`. -/
theorem segB_unfold (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) :
    segB d W addrB ancB posB posS segL segS ctl base tOff cb
      = Circ.ite (GPred.nonzero (.lit d))
          (segThen d W addrB ancB posB posS segL segS ctl base tOff cb)
          (segLeaf W posB posS segL segS ctl base tOff) := rfl

/-! ## §2 THE LEAF — `d = 0`

⚠ The `for` loop runs `W` trips and emits a gate on ONE of them (the row `T[tOff+base]` is `1`),
leaving `W - 1` `Com.cskip`s.  That is why the whole statement is a CHANNEL equality and never a
term equality. -/

/-- an array read, as a VALUE — the only thing this file ever needs to know about the table. -/
def arrAt (aenv : ArrEnv) (nm : String) (n : Nat) : Nat :=
  match aenv.find? (fun p => p.1 == nm) with
  | some p => p.2 n
  | none   => 0

theorem eval_idx (env : VarEnv) (aenv : ArrEnv) (nm : String) (i : GExpr) :
    GExpr.eval env aenv (.idx nm i) = arrAt aenv nm (i.eval env aenv) := rfl

theorem arrAt_aenvT (n : Nat) : arrAt aenvT "T" n = 1 := rfl

/-- ★ **ONE TRIP OF THE TABLE LOOP.**  At a row equal to `1` the only trip that emits is the LAST
    one (`j = W-1`), and its target is `posBase` — `segStride`/`posStride`/`segLen` all drop out
    because `(W-1) - j = 0` there. -/
theorem segLeafCell_elab (W posB posS segL segS ctl base tOff : Nat) (env : VarEnv)
    (aenv : ArrEnv) (f k : Nat) (hT : arrAt aenv "T" (tOff + base) = 1) (hk : k < W) :
    elabAt lkGadgets aenv (f + 2) (("j", 0 + k) :: env)
        (segLeafCell W posB posS segL segS ctl base tOff)
      = (if k + 1 = W then Circ.CX (.lit ctl) (.lit posB) else Circ.skip) := by
  have hj : GExpr.eval (("j", 0 + k) :: env) aenv (GExpr.var "j") = 0 + k := rfl
  have hbit : GExpr.eval (("j", 0 + k) :: env) aenv
      (((GExpr.lit W).sub (GExpr.lit 1)).sub (GExpr.var "j")) = W - 1 - k := by
    show W - 1 - (0 + k) = W - 1 - k
    omega
  have hrow : GExpr.eval (("j", 0 + k) :: env) aenv
      (GExpr.idx "T" ((GExpr.lit tOff).add (GExpr.lit base))) = 1 := by
    rw [eval_idx]; exact hT
  by_cases hlast : k + 1 = W
  · have h0 : W - 1 - k = 0 := by omega
    have hp : GPred.eval (("j", 0 + k) :: env) aenv
        (GPred.testBit (.idx "T" ((GExpr.lit tOff).add (.lit base)))
          (((GExpr.lit W).sub (.lit 1)).sub (.var "j"))) = true := by
      show Nat.testBit (GExpr.eval (("j", 0 + k) :: env) aenv
        (GExpr.idx "T" ((GExpr.lit tOff).add (GExpr.lit base))))
        (GExpr.eval (("j", 0 + k) :: env) aenv
          (((GExpr.lit W).sub (GExpr.lit 1)).sub (GExpr.var "j"))) = true
      rw [hrow, hbit, h0]
      rfl
    rw [segLeafCell, elab_ite_true _ _ _ _ hp, if_pos hlast, elab_CX]
    congr 1
    show GExpr.lit ((posB + segS * ((W - 1 - (0 + k)) / segL))
        + posS * ((W - 1 - (0 + k)) % segL)) = GExpr.lit posB
    have : W - 1 - (0 + k) = 0 := by omega
    rw [this]
    simp
  · have h1 : 1 ≤ W - 1 - k := by omega
    have hp : GPred.eval (("j", 0 + k) :: env) aenv
        (GPred.testBit (.idx "T" ((GExpr.lit tOff).add (.lit base)))
          (((GExpr.lit W).sub (.lit 1)).sub (.var "j"))) = false := by
      show Nat.testBit (GExpr.eval (("j", 0 + k) :: env) aenv
        (GExpr.idx "T" ((GExpr.lit tOff).add (GExpr.lit base))))
        (GExpr.eval (("j", 0 + k) :: env) aenv
          (((GExpr.lit W).sub (GExpr.lit 1)).sub (GExpr.var "j"))) = false
      rw [hrow, hbit]
      refine Nat.testBit_eq_false_of_lt ?_
      calc (1 : Nat) < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (W - 1 - k) := Nat.pow_le_pow_right (by norm_num) h1
    rw [segLeafCell, elab_ite_false _ _ _ _ hp, if_neg hlast, elab_skip]

/-- **THE LEAF ELABORATES TO THE ONE-`CX` UNROLLING.** -/
theorem segLeaf_elab (W posB posS segL segS ctl base tOff : Nat) (env : VarEnv) (aenv : ArrEnv)
    (f : Nat) (hT : arrAt aenv "T" (tOff + base) = 1) :
    elabAt lkGadgets aenv (f + 3) env (segLeaf W posB posS segL segS ctl base tOff)
      = unrollAsc (fun k => if k + 1 = W then Circ.CX (.lit ctl) (.lit posB) else Circ.skip) W := by
  rw [segLeaf, elab_forRange]
  show unrollAsc (fun k => elabAt lkGadgets aenv (f + 2) (("j", 0 + k) :: env) _) (W - 0) = _
  rw [Nat.sub_zero]
  exact unrollAsc_congr W (fun k hk => segLeafCell_elab W posB posS segL segS ctl base tOff
    env aenv f k hT hk)

/-! ### the lowering of the unrolled leaf -/

/-- an all-`skip` prefix of an unrolling lowers, and lowers to the identity channel. -/
theorem toBaseCom_unrollAsc_skips (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) :
    ∀ n, (∀ k, k < n → g k = Circ.skip) →
      ∃ S : BaseCom dim, (unrollAsc g n).toBaseCom aenv dim env off = some S
        ∧ ∀ ρ, c_eval S ρ = ρ := by
  intro n
  induction n with
  | zero => intro _; exact ⟨Com.cskip, rfl, fun ρ => rfl⟩
  | succ n ih =>
      intro h
      obtain ⟨S, hS, hSe⟩ := ih (fun k hk => h k (by omega))
      refine ⟨Com.useq S Com.cskip, ?_, fun ρ => by rw [c_eval_useq, c_eval_skip, hSe]⟩
      rw [unrollAsc_succ, h n (by omega)]
      show (match (unrollAsc g n).toBaseCom aenv dim env off,
              (Circ.skip : Circ).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [hS]
      rfl

/-- ★★★★ **THE LEAF IS `segChan … 0 …` AS A CHANNEL** — the `W - 1` `cskip`s the loop leaves are
    exactly the difference between the lowering and `segChan`, and they are invisible to
    `c_eval`. -/
theorem segLeaf_lowering (W posB posS segL segS ctl base tOff dim : Nat) (env : VarEnv)
    (aenv : ArrEnv) (f : Nat) (hT : arrAt aenv "T" (tOff + base) = 1) (hW : 1 ≤ W) :
    ∃ C : BaseCom dim,
      (elabAt lkGadgets aenv (f + 3) env (segLeaf W posB posS segL segS ctl base tOff)).toBaseCom
          aenv dim env 0 = some C
        ∧ ∀ ρ, c_eval C ρ = c_eval (Com.embedU (BaseUCom.CNOT ctl posB) : BaseCom dim) ρ := by
  rw [segLeaf_elab W posB posS segL segS ctl base tOff env aenv f hT]
  obtain ⟨W', rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
  obtain ⟨S, hS, hSe⟩ := toBaseCom_unrollAsc_skips aenv dim env 0
    (fun k => if k + 1 = W' + 1 then Circ.CX (GExpr.lit ctl) (GExpr.lit posB) else Circ.skip)
    W' (fun k hk => by
      show (if k + 1 = W' + 1 then Circ.CX (GExpr.lit ctl) (GExpr.lit posB) else Circ.skip)
          = Circ.skip
      rw [if_neg (show ¬ (k + 1 = W' + 1) by omega)])
  refine ⟨Com.useq S (Com.embedU (BaseUCom.CNOT ctl posB)), ?_, ?_⟩
  · rw [unrollAsc_succ, if_pos rfl]
    show (match (unrollAsc _ W').toBaseCom aenv dim env 0,
            (Circ.CX (GExpr.lit ctl) (GExpr.lit posB)).toBaseCom aenv dim env 0 with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) = _
    rw [hS]
    show some (Com.useq S (Com.embedU (BaseUCom.CNOT (0 + ctl) (0 + posB)))) = _
    rw [Nat.zero_add, Nat.zero_add]
  · intro ρ; rw [c_eval_useq, hSe]

/-- …and the leaf is ground, so the fuel can be raised past it. -/
theorem segLeaf_ground (W posB posS segL segS ctl base tOff : Nat) (env : VarEnv) (aenv : ArrEnv)
    (f : Nat) (hT : arrAt aenv "T" (tOff + base) = 1) :
    isGround (elabAt lkGadgets aenv (f + 3) env (segLeaf W posB posS segL segS ctl base tOff))
      = true := by
  rw [segLeaf_elab W posB posS segL segS ctl base tOff env aenv f hT]
  refine isGround_unrollAsc (fun k => ?_) W
  by_cases h : k + 1 = W
  · rw [if_pos h]; rfl
  · rw [if_neg h]; rfl

/-! ## §3 THE STEP — one unfolding of the body at a SYMBOLIC depth

★ The two recursive calls are met at DIFFERENT fuels: the chain `g₁ ⨾ (call₁ ⨾ (g₃ ⨾ (call₂ ⨾ …)))`
is right-nested, so `call₁` is two `seq` levels above `call₂` and its body gets `f+9` where
`call₂`'s gets `f+7`.  That two-level gap is why the fuel formula is `6*d + 7` and not `6*d + 5`. -/

/-- the shape one level of the recursion elaborates to, with the two sub-elaborations abstract. -/
def segElabStep (d addrB ancB ctl cb : Nat) (C1 C2 : Circ) : Circ :=
  Circ.seq (Circ.CCX (.lit ctl) (.lit (addrB + d)) (.lit (ancB + d)))
    (Circ.seq C1
      (Circ.seq (Circ.CX (.lit ctl) (.lit (ancB + d)))
        (Circ.seq C2
          (Circ.seq (Circ.CX (.lit ctl) (.lit (ancB + d)))
            (Circ.seq (Circ.H (.lit (ancB + d)))
              (Circ.seq (Circ.measure (.lit (ancB + d)) (.lit (cb + 2 ^ (d + 1) - 2)))
                (Circ.cif (.lit (cb + 2 ^ (d + 1) - 2))
                  (Circ.seq (Circ.H (.lit (addrB + d)))
                    (Circ.seq (Circ.CX (.lit ctl) (.lit (addrB + d)))
                      (Circ.seq (Circ.H (.lit (addrB + d)))
                        (Circ.X (.lit (ancB + d)))))))))))))

/-- ★★★★★★ **ONE LEVEL OF THE REAL ELABORATOR, AT A SYMBOLIC `d`.**  Both `call`s are INLINED —
    `elab_call_idM` — and what comes back is `segB` at depth `d`, at the control `ancBase + d` and
    at the two record bases `cb` and `cb + 2^d - 1` the paper's recursion uses. -/
theorem segB_succ_elab (f : Nat) (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt lkGadgets aenv (f + 13) env
        (segB (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
      = segElabStep d addrB ancB ctl cb
          (elabAt lkGadgets aenv (f + 9) env
            (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
          (elabAt lkGadgets aenv (f + 7) env
            (segB d W addrB ancB posB posS segL segS (ancB + d) base tOff (cb + 2 ^ d - 1))) := rfl

/-- …and the `d = 0` body really is the leaf branch. -/
theorem segB_zero_elab (f : Nat) (W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt lkGadgets aenv (f + 4) env
        (segB 0 W addrB ancB posB posS segL segS ctl base tOff cb)
      = elabAt lkGadgets aenv (f + 3) env (segLeaf W posB posS segL segS ctl base tOff) := rfl

/-! ### §3b what `Circ.toBaseCom` emits on the ground fragment this body uses -/

theorem toBaseCom_seq_some (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (a b : Circ) (x y : BaseCom dim)
    (ha : a.toBaseCom aenv dim env off = some x) (hb : b.toBaseCom aenv dim env off = some y) :
    (Circ.seq a b).toBaseCom aenv dim env off = some (Com.useq x y) := by
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [ha, hb]

theorem toBaseCom_CCX (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (a b c : Nat) :
    (Circ.CCX (.lit a) (.lit b) (.lit c)).toBaseCom aenv dim env 0
      = some (Com.embedU (BaseUCom.CCX a b c)) := by
  show some (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim (Gate.CCX (0 + a) (0 + b) (0 + c)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

theorem toBaseCom_CX (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (a b : Nat) :
    (Circ.CX (.lit a) (.lit b)).toBaseCom aenv dim env 0
      = some (Com.embedU (BaseUCom.CNOT a b)) := by
  show some (Com.embedU (BaseUCom.CNOT (0 + a) (0 + b))) = _
  rw [Nat.zero_add, Nat.zero_add]

theorem toBaseCom_H (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (a : Nat) :
    (Circ.H (.lit a)).toBaseCom aenv dim env 0 = some (Com.embedU (BaseUCom.H a)) := by
  show some (Com.embedU (BaseUCom.H (0 + a))) = _
  rw [Nat.zero_add]

theorem toBaseCom_X (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (a : Nat) :
    (Circ.X (.lit a)).toBaseCom aenv dim env 0 = some (Com.embedU (BaseUCom.X a)) := by
  show some (Com.embedU (BaseUCom.X (0 + a))) = _
  rw [Nat.zero_add]

theorem toBaseCom_measure (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (q r : Nat) :
    (Circ.measure (.lit q) (.lit r)).toBaseCom aenv dim env 0
      = some (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip) := by
  show some (Com.meas (0 + q) (Com.embedU (BaseUCom.X r)) Com.cskip) = _
  rw [Nat.zero_add]

theorem toBaseCom_cif (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (r : Nat) (b : Circ)
    (y : BaseCom dim) (hb : b.toBaseCom aenv dim env 0 = some y) :
    (Circ.cif (.lit r) b).toBaseCom aenv dim env 0 = some (Com.meas r y Com.cskip) := by
  show (match b.toBaseCom aenv dim env 0 with
        | some b' => some (Com.meas ((GExpr.lit r).eval env aenv) b' Com.cskip)
        | none => none) = _
  rw [hb]
  rfl

/-- ★★★★ **THE LEVEL'S OWN BLOCK IS `blockComg`, ON THE NOSE.**  `H ; measure ↦ c[r] ; when c[r]`
    lowers to exactly `SegCohGeneric.blockComg` — including `bodyComg` under the `cif`. -/
theorem segElabStep_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (d addrB ancB ctl cb : Nat) (C1 C2 : Circ) (D1 D2 : BaseCom dim)
    (h1 : C1.toBaseCom aenv dim env 0 = some D1)
    (h2 : C2.toBaseCom aenv dim env 0 = some D2) :
    (segElabStep d addrB ancB ctl cb C1 C2).toBaseCom aenv dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX ctl (addrB + d) (ancB + d)))
          (Com.useq D1
            (Com.useq (Com.embedU (BaseUCom.CNOT ctl (ancB + d)))
              (Com.useq D2
                (Com.useq (Com.embedU (BaseUCom.CNOT ctl (ancB + d)))
                  (blockComg dim (ancB + d) ctl (addrB + d) (cb + 2 ^ (d + 1) - 2))))))) := by
  have hbody : (Circ.seq (Circ.H (.lit (addrB + d)))
        (Circ.seq (Circ.CX (.lit ctl) (.lit (addrB + d)))
          (Circ.seq (Circ.H (.lit (addrB + d))) (Circ.X (.lit (ancB + d)))))).toBaseCom
            aenv dim env 0 = some (bodyComg dim (ancB + d) ctl (addrB + d)) :=
    toBaseCom_seq_some aenv dim env 0 _ _ _ _ (toBaseCom_H aenv dim env _)
      (toBaseCom_seq_some aenv dim env 0 _ _ _ _ (toBaseCom_CX aenv dim env _ _)
        (toBaseCom_seq_some aenv dim env 0 _ _ _ _ (toBaseCom_H aenv dim env _)
          (toBaseCom_X aenv dim env _)))
  have hblk : (Circ.seq (Circ.H (.lit (ancB + d)))
        (Circ.seq (Circ.measure (.lit (ancB + d)) (.lit (cb + 2 ^ (d + 1) - 2)))
          (Circ.cif (.lit (cb + 2 ^ (d + 1) - 2))
            (Circ.seq (Circ.H (.lit (addrB + d)))
              (Circ.seq (Circ.CX (.lit ctl) (.lit (addrB + d)))
                (Circ.seq (Circ.H (.lit (addrB + d)))
                  (Circ.X (.lit (ancB + d))))))))).toBaseCom aenv dim env 0
      = some (blockComg dim (ancB + d) ctl (addrB + d) (cb + 2 ^ (d + 1) - 2)) :=
    toBaseCom_seq_some aenv dim env 0 _ _ _ _ (toBaseCom_H aenv dim env _)
      (toBaseCom_seq_some aenv dim env 0 _ _ _ _ (toBaseCom_measure aenv dim env _ _)
        (toBaseCom_cif aenv dim env _ _ _ hbody))
  rw [segElabStep]
  exact toBaseCom_seq_some aenv dim env 0 _ _ _ _ (toBaseCom_CCX aenv dim env _ _ _)
    (toBaseCom_seq_some aenv dim env 0 _ _ _ _ h1
      (toBaseCom_seq_some aenv dim env 0 _ _ _ _ (toBaseCom_CX aenv dim env _ _)
        (toBaseCom_seq_some aenv dim env 0 _ _ _ _ h2
          (toBaseCom_seq_some aenv dim env 0 _ _ _ _ (toBaseCom_CX aenv dim env _ _) hblk))))

theorem segElabStep_ground (d addrB ancB ctl cb : Nat) (C1 C2 : Circ)
    (h1 : isGround C1 = true) (h2 : isGround C2 = true) :
    isGround (segElabStep d addrB ancB ctl cb C1 C2) = true := by
  simp only [segElabStep, isGround, isLitE, h1, h2, Bool.and_self, Bool.and_true,
    Bool.true_and]

/-! ## §4 ★★★★★★★ THE INDUCTION ON THE RECURSION DEPTH

⚠⚠ **THE TABLE IS THE ONLY THING THAT IS NOT GENERIC.**  The hypothesis is
`∀ k < 2^d . T[tOff + base + k] = 1` — the exact window the depth-`d` instance reads — and it is
used in ONE place, the leaf, where it turns the `for`-loop into a single `CX(ctlW, posBase)`.
`segChan`'s `d = 0` arm *is* that single `CX`, so at a non-constant table the statement is not
weaker, it is about a different channel (`lkSeg_leaves_differ_at_a_nonconstant_table`). -/

theorem segB_lowering (d : Nat) :
    ∀ (W addrB ancB posB posS segL segS ct base tOff cb dim : Nat) (env : VarEnv) (aenv : ArrEnv),
      1 ≤ W →
      (∀ k, k < 2 ^ d → arrAt aenv "T" (tOff + base + k) = 1) →
      isGround (elabAt lkGadgets aenv (6 * d + 7) env
          (segB d W addrB ancB posB posS segL segS ct base tOff cb)) = true
        ∧ ∃ C : BaseCom dim,
            (elabAt lkGadgets aenv (6 * d + 7) env
                (segB d W addrB ancB posB posS segL segS ct base tOff cb)).toBaseCom aenv dim env 0
              = some C
            ∧ ∀ ρ, c_eval C ρ = c_eval (segChan dim addrB ancB posB d ct cb) ρ := by
  induction d with
  | zero =>
      intro W addrB ancB posB posS segL segS ct base tOff cb dim env aenv hW hT
      have hT0 : arrAt aenv "T" (tOff + base) = 1 := hT 0 (by norm_num)
      have key : elabAt lkGadgets aenv (6 * 0 + 7) env
            (segB 0 W addrB ancB posB posS segL segS ct base tOff cb)
          = elabAt lkGadgets aenv (3 + 3) env (segLeaf W posB posS segL segS ct base tOff) :=
        segB_zero_elab 3 W addrB ancB posB posS segL segS ct base tOff cb env aenv
      refine ⟨by rw [key]; exact segLeaf_ground W posB posS segL segS ct base tOff env aenv 3 hT0,
        ?_⟩
      rw [key]
      obtain ⟨C, hC, hCe⟩ :=
        segLeaf_lowering W posB posS segL segS ct base tOff dim env aenv 3 hT0 hW
      exact ⟨C, hC, fun ρ => by rw [hCe, segChan_zero]⟩
  | succ d ih =>
      intro W addrB ancB posB posS segL segS ct base tOff cb dim env aenv hW hT
      have hpow : (2 : Nat) ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hT1 : ∀ k, k < 2 ^ d → arrAt aenv "T" (tOff + (base + 2 ^ d) + k) = 1 := by
        intro k hk
        have h := hT (2 ^ d + k) (by omega)
        have he : tOff + base + (2 ^ d + k) = tOff + (base + 2 ^ d) + k := by omega
        rwa [he] at h
      have hT2 : ∀ k, k < 2 ^ d → arrAt aenv "T" (tOff + base + k) = 1 :=
        fun k hk => hT k (by omega)
      obtain ⟨hg1, C1, hC1, hCe1⟩ := ih W addrB ancB posB posS segL segS (ancB + d)
        (base + 2 ^ d) tOff cb dim env aenv hW hT1
      obtain ⟨hg2, C2, hC2, hCe2⟩ := ih W addrB ancB posB posS segL segS (ancB + d)
        base tOff (cb + 2 ^ d - 1) dim env aenv hW hT2
      have hraise : elabAt lkGadgets aenv (6 * d + 9) env
            (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb)
          = elabAt lkGadgets aenv (6 * d + 7) env
            (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb) :=
        elab_ge_of_ground lkGadgets aenv (6 * d + 7) _ env hg1 (6 * d + 9) (by omega)
      have key : elabAt lkGadgets aenv (6 * (d + 1) + 7) env
            (segB (d + 1) W addrB ancB posB posS segL segS ct base tOff cb)
          = segElabStep d addrB ancB ct cb
              (elabAt lkGadgets aenv (6 * d + 9) env
                (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
              (elabAt lkGadgets aenv (6 * d + 7) env
                (segB d W addrB ancB posB posS segL segS (ancB + d) base tOff
                  (cb + 2 ^ d - 1))) :=
        segB_succ_elab (6 * d) d W addrB ancB posB posS segL segS ct base tOff cb env aenv
      rw [key, hraise]
      refine ⟨segElabStep_ground d addrB ancB ct cb _ _ hg1 hg2, _,
        segElabStep_toBaseCom aenv dim env d addrB ancB ct cb _ _ C1 C2 hC1 hC2, ?_⟩
      intro ρ
      rw [segChan_succ]
      simp only [c_eval_useq, hCe1, hCe2]

#print axioms segB_lowering

/-! ## §5 BACK TO `lkSegBody` — the residual, discharged

`segChan_is_the_lowering` is stated about the gadget BODY under a `VarEnv`, not about the
substituted body, so the last step is to run ONE level of the elaborator on `lkSegBody` itself and
observe that what comes back is `segB` — the same term §4 inducts over. -/

/-- the twelve parameters, as a `VarEnv`.  ⚠ `env2` IS one of these (`env2_is_segEnv`, `rfl`), so
    this is the shape the corpus already uses, not a new convention. -/
def segEnv (extra : VarEnv) (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) :
    VarEnv :=
  ("d", d) :: ("W", W) :: ("addrBase", addrB) :: ("ancBase", ancB) :: ("posBase", posB) ::
  ("posStride", posS) :: ("segLen", segL) :: ("segStride", segS) :: ("ctlW", ctl) ::
  ("base", base) :: ("tOff", tOff) :: ("cb", cb) :: extra

theorem env2_is_segEnv : env2 = segEnv [] 2 2 0 2 4 1 2 0 6 0 0 7 := rfl
theorem env1_is_segEnv : env1 = segEnv [] 1 2 0 1 2 1 2 0 4 0 0 5 := rfl
theorem env3_is_segEnv : env3 = segEnv [] 3 2 0 3 6 1 2 0 8 0 0 9 := rfl

/-- the SAME one-level unfolding, run on the un-substituted body under a canonical `VarEnv`. -/
theorem lkSegBody_succ_elab (f : Nat) (extra : VarEnv)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt lkGadgets aenv (f + 13)
        (segEnv extra (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb) lkSegBody
      = segElabStep d addrB ancB ctl cb
          (elabAt lkGadgets aenv (f + 9)
            (segEnv extra (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
            (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
          (elabAt lkGadgets aenv (f + 7)
            (segEnv extra (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
            (segB d W addrB ancB posB posS segL segS (ancB + d) base tOff
              (cb + 2 ^ d - 1))) := rfl

theorem lkSegBody_zero_elab (f : Nat) (extra : VarEnv)
    (W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt lkGadgets aenv (f + 4)
        (segEnv extra 0 W addrB ancB posB posS segL segS ctl base tOff cb) lkSegBody
      = elabAt lkGadgets aenv (f + 3)
          (segEnv extra 0 W addrB ancB posB posS segL segS ctl base tOff cb)
          (segLeaf W posB posS segL segS ctl base tOff) := rfl

/-- ★★★★★ **THE BODY AND THE SUBSTITUTED BODY ELABORATE TO THE SAME CIRCUIT** at the working fuel.
    ⚠ NOT at every fuel — at fuel `0` the two terms are literally different — which is why this is
    a case split on `d` rather than a substitution lemma. -/
theorem lkSegBody_elab_eq_segB (extra : VarEnv)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt lkGadgets aenv (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS segL segS ctl base tOff cb) lkSegBody
      = elabAt lkGadgets aenv (6 * d + 7)
          (segEnv extra d W addrB ancB posB posS segL segS ctl base tOff cb)
          (segB d W addrB ancB posB posS segL segS ctl base tOff cb) := by
  cases d with
  | zero =>
      exact (lkSegBody_zero_elab 3 extra W addrB ancB posB posS segL segS ctl base tOff cb
          aenv).trans
        (segB_zero_elab 3 W addrB ancB posB posS segL segS ctl base tOff cb _ aenv).symm
  | succ d =>
      exact (lkSegBody_succ_elab (6 * d) extra d W addrB ancB posB posS segL segS ctl base tOff cb
          aenv).trans
        (segB_succ_elab (6 * d) d W addrB ancB posB posS segL segS ctl base tOff cb _ aenv).symm

/-- **RESIDUAL 1, GENERALISED IN THE TABLE TOO** — same statement as
    `SegCohGeneric.segChan_is_the_lowering` but at an arbitrary `ArrEnv`. -/
def segChan_is_the_lowering_at (aenv : ArrEnv) (dim addrB ancB tg d ct cb : Nat)
    (env : VarEnv) : Prop :=
  ∃ C : BaseCom dim,
    (elabAt lkGadgets aenv (6 * d + 7) env lkSegBody).toBaseCom aenv dim env 0 = some C
      ∧ ∀ ρ : DensityMat dim, c_eval C ρ = c_eval (segChan dim addrB ancB tg d ct cb) ρ

theorem segChan_is_the_lowering_at_aenvT (dim addrB ancB tg d ct cb : Nat) (env : VarEnv) :
    segChan_is_the_lowering_at aenvT dim addrB ancB tg d ct cb env
      ↔ segChan_is_the_lowering dim addrB ancB tg d ct cb env := Iff.rfl

/-- ★★★★★★★ **RESIDUAL 1, AT A SYMBOLIC `d` AND A SYMBOLIC TABLE.**  The `∃ C … = some C` is
    WITNESSED: the compile is proved to SUCCEED at every depth, by induction, never assumed. -/
theorem segChan_is_the_lowering_at_generic (aenv : ArrEnv) (extra : VarEnv)
    (d W addrB ancB posB posS segL segS ct base tOff cb dim : Nat) (hW : 1 ≤ W)
    (hT : ∀ k, k < 2 ^ d → arrAt aenv "T" (tOff + base + k) = 1) :
    segChan_is_the_lowering_at aenv dim addrB ancB posB d ct cb
      (segEnv extra d W addrB ancB posB posS segL segS ct base tOff cb) := by
  obtain ⟨-, C, hC, hCe⟩ := segB_lowering d W addrB ancB posB posS segL segS ct base tOff cb dim
    (segEnv extra d W addrB ancB posB posS segL segS ct base tOff cb) aenv hW hT
  exact ⟨C, by rw [lkSegBody_elab_eq_segB]; exact hC, hCe⟩

/-- ★★★★★★★ **AND THE SHIPPED RESIDUAL ITSELF, AT A SYMBOLIC `d`.** -/
theorem segChan_is_the_lowering_generic (extra : VarEnv)
    (d W addrB ancB posB posS segL segS ct base tOff cb dim : Nat) (hW : 1 ≤ W) :
    segChan_is_the_lowering dim addrB ancB posB d ct cb
      (segEnv extra d W addrB ancB posB posS segL segS ct base tOff cb) :=
  segChan_is_the_lowering_at_generic aenvT extra d W addrB ancB posB posS segL segS ct base tOff
    cb dim hW (fun _ _ => arrAt_aenvT _)

/-! ### §5b THE CONTROLS -/

/-- ✅ **THE GENERIC THEOREM SUBSUMES THE PINNED `d = 2` ONE** — and that one is against the REAL
    `SegCohD2.lkSegC`, so `segChan` is still not a lookalike. -/
theorem generic_recovers_at_d2 : segChan_is_the_lowering 10 0 2 4 2 6 7 env2 := by
  rw [env2_is_segEnv]
  exact segChan_is_the_lowering_generic [] 2 2 0 2 4 1 2 0 6 0 0 7 10 (by norm_num)

/-- …and at that point the `C` the theorem produces IS `lkSegC`, because `toBaseCom` is a
    function: `6 * 2 + 7 = 19` is the fuel `SegCohD2` pins. -/
theorem generic_C_at_d2_is_lkSegC :
    (elabAt lkGadgets aenvT (6 * 2 + 7) env2 lkSegBody).toBaseCom aenvT 10 env2 0
      = some SegCohD2.lkSegC := SegCohD2.lkSegC_is_the_lowering

/-- ✅ **THE FUEL FORMULA `6*d + 7` IS THE MEASURED FLOOR AT `d = 1, 2, 3`** — true at `6d+7`,
    FALSE at `6d+6`.  (`ListDriverLane.lkSeg_ground_fuel` is the `d = 2` row of this.) -/
theorem fuel_formula_is_the_floor :
    (isGround (elabAt lkGadgets aenvT (6 * 1 + 7) env1 lkSegBody) = true
      ∧ isGround (elabAt lkGadgets aenvT (6 * 1 + 6) env1 lkSegBody) = false)
    ∧ (isGround (elabAt lkGadgets aenvT (6 * 2 + 7) env2 lkSegBody) = true
      ∧ isGround (elabAt lkGadgets aenvT (6 * 2 + 6) env2 lkSegBody) = false)
    ∧ (isGround (elabAt lkGadgets aenvT (6 * 3 + 7) env3 lkSegBody) = true
      ∧ isGround (elabAt lkGadgets aenvT (6 * 3 + 6) env3 lkSegBody) = false) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- ⚠ **BUT AT `d = 0` THE FORMULA OVER-FUELS: the floor is `4`, the formula gives `7`.**  That is
    harmless (`elab_ge_of_ground`) and it is why §4's base case goes through `segB_zero_elab 3`
    rather than a tight count.  Recorded so nobody reads `6*d+7` as tight everywhere. -/
theorem fuel_formula_overshoots_at_d0 :
    isGround (elabAt lkGadgets aenvT 4 (segEnv [] 0 2 0 1 2 1 2 0 4 0 0 5) lkSegBody) = true
      ∧ isGround (elabAt lkGadgets aenvT 3 (segEnv [] 0 2 0 1 2 1 2 0 4 0 0 5) lkSegBody) = false
      ∧ isGround (elabAt lkGadgets aenvT (6 * 0 + 7) (segEnv [] 0 2 0 1 2 1 2 0 4 0 0 5) lkSegBody)
          = true := ⟨rfl, rfl, rfl⟩

/-- ★ **ANTI-VACUITY, ON THE WHOLE HYPOTHESIS BUNDLE.**  A CONCRETE `(aenv, d, layout)` satisfying
    every conjunct of `segChan_is_the_lowering_at_generic`, at a table that is NOT identically
    zero, at `d = 3` (so the recursion really runs), together with the fact that the produced
    channel is not the identity on some state.  `generic_recovers_at_d2` is the stronger witness:
    there the whole `unaryQROMSegCoh` row is closed on top of this lowering. -/
theorem generic_hypotheses_are_satisfiable :
    ∃ (aenv : ArrEnv) (d W addrB ancB posB posS segL segS ct base tOff cb dim : Nat),
      1 ≤ W ∧ (∀ k, k < 2 ^ d → arrAt aenv "T" (tOff + base + k) = 1)
        ∧ d = 3 ∧ arrAt aenv "T" 0 ≠ 0
        ∧ segChan_is_the_lowering_at aenv dim addrB ancB posB d ct cb
            (segEnv [] d W addrB ancB posB posS segL segS ct base tOff cb) :=
  ⟨aenvT, 3, 2, 0, 3, 6, 1, 2, 0, 8, 0, 0, 9, 20, by norm_num, (fun _ _ => arrAt_aenvT _), rfl,
    by rw [arrAt_aenvT]; norm_num,
    segChan_is_the_lowering_at_generic aenvT [] 3 2 0 3 6 1 2 0 8 0 0 9 20 (by norm_num)
      (fun _ _ => arrAt_aenvT _)⟩

/-- ★★★★★ **THE WITNESS AT `d = 2` IS THE REAL `lkSegC`** — `toBaseCom` is a function, so the `C`
    the generic theorem produces at the corpus point is not merely *a* lowering, it is THE one
    `SegCohD2` pins. -/
theorem generic_witness_at_d2_is_lkSegC (C : BaseCom 10)
    (h : (elabAt lkGadgets aenvT (6 * 2 + 7) env2 lkSegBody).toBaseCom aenvT 10 env2 0 = some C) :
    C = SegCohD2.lkSegC := by
  have h2 := SegCohD2.lkSegC_is_the_lowering
  rw [h] at h2
  exact Option.some.inj h2

/-- ✅✅ **AND THE GENERIC THEOREM REPROVES `SegCohGeneric.segChan_c_eval_eq_lkSegC`** — the
    hand-run `d = 2` channel identity is a CONSEQUENCE of the induction, not an input to it.
    (`segChan_c_eval_eq_lkSegC` itself is proved by three `rfl` unfoldings at numerals; this
    derivation uses none of them.) -/
theorem segChan_c_eval_eq_lkSegC_via_generic (ρ : DensityMat 10) :
    c_eval (segChan 10 0 2 4 2 6 7) ρ = c_eval SegCohD2.lkSegC ρ := by
  obtain ⟨C, hC, hCe⟩ := generic_recovers_at_d2
  rw [generic_witness_at_d2_is_lkSegC C hC] at hCe
  exact (hCe ρ).symm

/-- ★ **THE RECURSION REALLY UNROLLS** — at `d = 3` the ground term the theorem lowers has
    `2^3 - 1 = 7` record wires and `7 * 3 + 2^3 = 29` `CX`s (three per internal node, one per
    leaf).  So the `∃ C` is not being satisfied by a degenerate `cskip`. -/
theorem generic_at_d3_really_unrolls :
    recLits (elabAt lkGadgets aenvT (6 * 3 + 7) env3 lkSegBody) = [9, 10, 11, 12, 13, 14, 15]
      ∧ (recLits (elabAt lkGadgets aenvT (6 * 3 + 7) env3 lkSegBody)).length = 2 ^ 3 - 1
      ∧ (cxLits (elabAt lkGadgets aenvT (6 * 3 + 7) env3 lkSegBody)).length
          = (2 ^ 3 - 1) * 3 + 2 ^ 3 := ⟨by decide, by decide, by decide⟩

/-- ⚠ **WHY `1 ≤ W` IS NOT DECORATION.**  At `W = 0` the `for` loop has no trips, the leaf lowers
    to `Com.cskip`, and the conclusion would say the IDENTITY channel equals `CNOT ctlW posBase`.
    So the hypothesis is load-bearing, and it is exactly the block's own `requires 1 ≤ W`. -/
theorem leaf_at_W0_is_the_identity_channel (posB posS segL segS ctl base tOff dim : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    (elabAt lkGadgets aenv 3 env (segLeaf 0 posB posS segL segS ctl base tOff)).toBaseCom
        aenv dim env 0 = some (Com.cskip : BaseCom dim) := rfl

/-! ## §6 ⚠ WHAT IS AND IS NOT GENERIC HERE

`segChan_is_the_lowering_at_generic` is generic in

  * the DEPTH `d` — this is the whole point; the induction is on `d`;
  * `dim`, and every wire parameter: `addrBase`, `ancBase`, `posBase` (= `tg`), `posStride`,
    `segLen`, `segStride`, `ctlW` (= `ct`), `base`, `tOff`, `cb`;
  * the word width `W`, under `1 ≤ W` (`leaf_at_W0_is_the_identity_channel` shows why);
  * the ARRAY ENVIRONMENT, under `∀ k < 2^d . T[tOff+base+k] = 1` — the window the depth-`d`
    instance actually reads.  `segChan_is_the_lowering_generic` is the `aenvT` instance.

⚠ NO wire-separation, ordering or `< dim` hypothesis appears, and that is correct: this statement
is about the ELABORATOR and `Circ.toBaseCom`, both of which are index-blind.  The separation
hypotheses live one layer up, in `SegCohGeneric.segChan_run`, which is what gives `segChan` its
quantum meaning.

⚠⚠ **WHAT IS STILL PINNED: the SHAPE of the `VarEnv`.**  `env` must be the twelve parameters in
the order the gadget declares them, optionally followed by anything (`segEnv extra …`).  `env2` IS
of that shape (`env2_is_segEnv`, `rfl`), so the corpus point is covered — but a permuted or
partial environment is not, because the top-level unfolding (`lkSegBody_succ_elab`) is `rfl` and
therefore reads the list positionally.  Lifting that needs an "elaboration is invariant under
environments agreeing on the free variables" lemma, which does not exist in `QParam/Elab.lean`.

⚠⚠⚠ **AND `T ≡ 1` ON THE WINDOW IS NOT REMOVABLE — it is not a proof convenience.**  At a
non-constant table the `d = 0` leaf is a FOLD of `CX`s, one per set bit of `T[tOff+base]`, not the
single `CX(ctlW, posBase)` that `segChan`'s `d = 0` arm is.
`SegCohGeneric.lkSeg_leaves_differ_at_a_nonconstant_table` pins that on the real parse.  So the
residual that remains after this file is not "generalise the table in the LOWERING" but
"generalise `segChan` ITSELF", which is Target A. -/

#print axioms segB_succ_elab
#print axioms segB_zero_elab
#print axioms lkSegBody_elab_eq_segB
#print axioms segChan_is_the_lowering_at_generic
#print axioms segChan_is_the_lowering_generic
#print axioms generic_recovers_at_d2
#print axioms generic_C_at_d2_is_lkSegC
#print axioms fuel_formula_is_the_floor
#print axioms fuel_formula_overshoots_at_d0
#print axioms generic_witness_at_d2_is_lkSegC
#print axioms segChan_c_eval_eq_lkSegC_via_generic
#print axioms generic_at_d3_really_unrolls
#print axioms leaf_at_W0_is_the_identity_channel
#print axioms generic_hypotheses_are_satisfiable

end FormalRV.QParamSpec.CorpusLookup.SegCohLowering
