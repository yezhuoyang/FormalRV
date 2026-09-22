/-
  FormalRV.Audit.Gidney2025.Semantic.LookupPPRow —
  ★★★★★★★ **STEP 7 OF `lookupPP`: THE THREE STAGES MEET THE PARSE.**

  `lookupPP`'s body is three statements:

      powerProduct(a, addrBase, ppBase) @ id()
      <the ANF table loop>
      powerProductRelease(a, addrBase, ppBase, cb) @ id()

  The two calls carry the IDENTITY placement, so `elab_call_idM` inlines each callee's body with
  its parameters replaced by LITERALS.  ⚠ THAT IS WHY EVERY LOWERING LEMMA IN THIS LANE IS
  EXPRESSION-PARAMETRIC: after inlining the body no longer mentions `var "ppBase"`, it mentions
  `lit <the caller's ppBase>`, and a lemma stated over the variable cannot be applied to it.

  §1 `powerProduct`'s body, lowered at `gGadgets`.  GE2021's lane proves the same body at
     `geGadgets`; the bodies are byte-identical (`g25_pp_is_the_parse`) and the proof never looks a
     gadget up, because `powerProduct` contains no call.  The SEMANTICS is reused verbatim
     (`SemanticProof.ppWhole_basis`); only the lowering is re-run here.
-/
import FormalRV.Audit.Gidney2025.Semantic.LookupTableCircuit
import FormalRV.Audit.GidneyEkera2021.Semantic.PowerProduct
open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.LookupPP

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.BasisRail (pureOf toBaseCom_unrollAsc)
open FormalRV.Examples.Lookup.SegCohLowering
  (arrAt toBaseCom_seq_some toBaseCom_CX toBaseCom_CCX toBaseCom_X)
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Examples.MeasAdder.Spec (Frames)
open FormalRV.Examples.MeasAdder (MxLC MxLC_pure_seq)
open FormalRV.Framework (update update_comm)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppInnerCom ppOuterCom ppFold ppPrefixAct)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ## §1.  `powerProduct`'s BODY, EXPRESSION-PARAMETRIC. -/

/-- `powerProduct`'s body with its three parameters abstract. -/
def ppLoopE (kE abE pbE : GExpr) : Circ :=
  Circ.seq (Circ.X pbE)
    (Circ.seq (Circ.CX abE (pbE.add (GExpr.lit 1)))
      (Circ.forRange "i" (GExpr.lit 1) kE
        (Circ.seq
          (Circ.CX (abE.add (GExpr.var "i")) (pbE.add ((GExpr.lit 2).pow (GExpr.var "i"))))
          (Circ.forRange "S" (GExpr.lit 1) ((GExpr.lit 2).pow (GExpr.var "i"))
            (Circ.CCX (pbE.add (GExpr.var "S")) (abE.add (GExpr.var "i"))
              ((pbE.add (GExpr.var "S")).add ((GExpr.lit 2).pow (GExpr.var "i"))))))))

/-- ★★★★★ **THE TRANSCRIPTION IS `70_Gidney2025.prog`'s OWN `powerProduct`** — and it is
byte-identical to `60_GE2021.prog`'s, which is why the semantics is pure reuse. -/
theorem g25_pp_is_the_parse :
    (GadgetEnv.find gGadgets "powerProduct").map (·.body)
      = some (ppLoopE (.var "k") (.var "addrBase") (.var "ppBase")) := rfl

theorem g25_pp_params :
    (GadgetEnv.find gGadgets "powerProduct").map (·.params)
      = some ["k", "addrBase", "ppBase"] := rfl

/-- ★★★★ **THE INNER LOOP LOWERS.**  ⚠ two environments: `elabAt` reads the loop-extended `eenv`,
`toBaseCom` reads the gadget's `venv`.  ⚠ `for 1 ≤ S` re-indexes: trip `s` carries `S = 1 + s`. -/
theorem g25_pp_inner_lower (dim addrBase ppBase i gf : Nat) (abE pbE : GExpr) (aenv : ArrEnv)
    (eenv venv : VarEnv)
    (hi0 : (GExpr.var "i").eval eenv aenv = i)
    (hab : ∀ x : Nat, abE.eval (("S", x) :: eenv) aenv = addrBase)
    (hpb : ∀ x : Nat, pbE.eval (("S", x) :: eenv) aenv = ppBase)
    (hi : ∀ x : Nat, (GExpr.var "i").eval (("S", x) :: eenv) aenv = i) :
    (elabAt gGadgets aenv (gf + 2) eenv
        (Circ.forRange "S" (GExpr.lit 1) ((GExpr.lit 2).pow (GExpr.var "i"))
          (Circ.CCX (pbE.add (GExpr.var "S")) (abE.add (GExpr.var "i"))
            ((pbE.add (GExpr.var "S")).add ((GExpr.lit 2).pow (GExpr.var "i")))))).toBaseCom
        aenv dim venv 0
      = some ((List.range (2 ^ i - 1)).foldl
          (fun acc s => Com.useq acc (ppInnerCom dim addrBase ppBase i s)) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  have hcnt : ((GExpr.lit 2).pow (GExpr.var "i")).eval eenv aenv - (GExpr.lit 1).eval eenv aenv
      = 2 ^ i - 1 := by
    show 2 ^ ((GExpr.var "i").eval eenv aenv) - 1 = _
    rw [hi0]
  have hlo : (GExpr.lit 1).eval eenv aenv = 1 := rfl
  rw [hcnt, hlo]
  refine toBaseCom_unrollAsc aenv dim venv 0 _
    (fun s => ppInnerCom dim addrBase ppBase i s) (fun s => ?_) (2 ^ i - 1)
  rw [FormalRV.QParam.elab_CCX]
  have hS : ∀ x : Nat, (GExpr.var "S").eval (("S", x) :: eenv) aenv = x := by
    intro x; simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  have h1 : (pbE.add (GExpr.var "S")).eval (("S", 1 + s) :: eenv) aenv = ppBase + (1 + s) := by
    show pbE.eval _ aenv + (GExpr.var "S").eval _ aenv = _
    rw [hpb (1 + s), hS (1 + s)]
  have h2 : (abE.add (GExpr.var "i")).eval (("S", 1 + s) :: eenv) aenv = addrBase + i := by
    show abE.eval _ aenv + (GExpr.var "i").eval _ aenv = _
    rw [hab (1 + s), hi (1 + s)]
  have h3 : ((pbE.add (GExpr.var "S")).add ((GExpr.lit 2).pow (GExpr.var "i"))).eval
      (("S", 1 + s) :: eenv) aenv = ppBase + (1 + s) + 2 ^ i := by
    show (pbE.add (GExpr.var "S")).eval _ aenv + 2 ^ (GExpr.var "i").eval _ aenv = _
    rw [h1, hi (1 + s)]
  rw [h1, h2, h3]
  exact toBaseCom_CCX aenv dim venv _ _ _

/-- ★★★★ **THE OUTER LOOP LOWERS.** -/
theorem g25_pp_outer_lower (dim addrBase ppBase k gf : Nat) (kE abE pbE : GExpr) (aenv : ArrEnv)
    (env : VarEnv)
    (hk : kE.eval env aenv = k)
    (hab : ∀ x y : Nat, abE.eval (("S", y) :: ("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x y : Nat, pbE.eval (("S", y) :: ("i", x) :: env) aenv = ppBase)
    (habi : ∀ x : Nat, abE.eval (("i", x) :: env) aenv = addrBase)
    (hpbi : ∀ x : Nat, pbE.eval (("i", x) :: env) aenv = ppBase) :
    (elabAt gGadgets aenv (gf + 4) env
        (Circ.forRange "i" (GExpr.lit 1) kE
          (Circ.seq
            (Circ.CX (abE.add (GExpr.var "i")) (pbE.add ((GExpr.lit 2).pow (GExpr.var "i"))))
            (Circ.forRange "S" (GExpr.lit 1) ((GExpr.lit 2).pow (GExpr.var "i"))
              (Circ.CCX (pbE.add (GExpr.var "S")) (abE.add (GExpr.var "i"))
                ((pbE.add (GExpr.var "S")).add
                  ((GExpr.lit 2).pow (GExpr.var "i")))))))).toBaseCom aenv dim env 0
      = some ((List.range (k - 1)).foldl
          (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  have hcnt : kE.eval env aenv - (GExpr.lit 1).eval env aenv = k - 1 := by rw [hk]; rfl
  have hlo : (GExpr.lit 1).eval env aenv = 1 := rfl
  rw [hcnt, hlo]
  refine toBaseCom_unrollAsc aenv dim env 0 _
    (fun t => ppOuterCom dim addrBase ppBase t) (fun t => ?_) (k - 1)
  have hiv : (GExpr.var "i").eval (("i", 1 + t) :: env) aenv = 1 + t := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [FormalRV.QParam.elab_seq]
  show _ = some (Com.useq _ _)
  refine toBaseCom_seq_some aenv dim env 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_CX]
    have h1 : (abE.add (GExpr.var "i")).eval (("i", 1 + t) :: env) aenv = addrBase + (1 + t) := by
      show abE.eval _ aenv + (GExpr.var "i").eval _ aenv = _
      rw [habi (1 + t), hiv]
    have h2 : (pbE.add ((GExpr.lit 2).pow (GExpr.var "i"))).eval (("i", 1 + t) :: env) aenv
        = ppBase + 2 ^ (1 + t) := by
      show pbE.eval _ aenv + 2 ^ (GExpr.var "i").eval _ aenv = _
      rw [hpbi (1 + t), hiv]
    rw [h1, h2]
    exact toBaseCom_CX aenv dim env _ _
  · exact g25_pp_inner_lower dim addrBase ppBase (1 + t) gf abE pbE aenv (("i", 1 + t) :: env) env
      hiv (fun x => hab (1 + t) x) (fun x => hpb (1 + t) x) (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])

/-- ★★★★★ **`powerProduct`'s WHOLE BODY LOWERS** — prefix, then the outer fold.
⚠ THE BODY IS RIGHT-NESTED: `seq X (seq CX loop)`, so the lowering is `useq X (useq CX fold)`. -/
theorem g25_pp_lower (dim addrBase ppBase k gf : Nat) (kE abE pbE : GExpr) (aenv : ArrEnv)
    (env : VarEnv)
    (hk : kE.eval env aenv = k)
    (hab0 : abE.eval env aenv = addrBase)
    (hpb0 : pbE.eval env aenv = ppBase)
    (habi : ∀ x : Nat, abE.eval (("i", x) :: env) aenv = addrBase)
    (hpbi : ∀ x : Nat, pbE.eval (("i", x) :: env) aenv = ppBase)
    (hab : ∀ x y : Nat, abE.eval (("S", y) :: ("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x y : Nat, pbE.eval (("S", y) :: ("i", x) :: env) aenv = ppBase) :
    (elabAt gGadgets aenv (gf + 6) env (ppLoopE kE abE pbE)).toBaseCom aenv dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.X ppBase))
          (Com.useq (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))
            ((List.range (k - 1)).foldl
              (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip))) := by
  rw [ppLoopE, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq_some aenv dim env 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_X, hpb0]
    exact toBaseCom_X aenv dim env _
  · rw [FormalRV.QParam.elab_seq]
    refine toBaseCom_seq_some aenv dim env 0 _ _ _ _ ?_ ?_
    · rw [FormalRV.QParam.elab_CX]
      have h1 : (pbE.add (GExpr.lit 1)).eval env aenv = ppBase + 1 := by
        show pbE.eval env aenv + 1 = _
        rw [hpb0]
      rw [hab0, h1]
      exact toBaseCom_CX aenv dim env _ _
    · exact g25_pp_outer_lower dim addrBase ppBase k gf kE abE pbE aenv env hk hab hpb habi hpbi


/-! ## §2.  `lookupPP`'s OWN BODY, AND THE TWO INLINED CALLS. -/

/-- ★ a variable lookup skips a binding for a DIFFERENT name — this is what lets the loop-extended
environments the two nested `forRange`s create be discharged from the top-level hypotheses. -/
theorem eval_var_cons (n m : String) (x : Nat) (env : VarEnv) (aenv : ArrEnv)
    (h : (m == n) = false) :
    (GExpr.var n).eval ((m, x) :: env) aenv = (GExpr.var n).eval env aenv := by
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, h, Bool.false_eq_true, if_false]

/-- the parsed body of `lookupPP`, verbatim. -/
def lookupPPBody : Circ :=
  Circ.seq
    (Circ.call "powerProduct"
      [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] (MapExpr.gen (GExpr.var "#i")))
    (Circ.seq
      (FormalRV.Audit.Gidney2025.TableLoop.tblLoopCirc (GExpr.var "a") (GExpr.var "W")
        (GExpr.var "ppBase") (GExpr.var "posBase") (GExpr.var "posStride") (GExpr.var "tOff"))
      (Circ.call "powerProductRelease"
        [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase", GExpr.var "cb"]
        (MapExpr.gen (GExpr.var "#i"))))

/-- ★★★★★ **THE TRANSCRIPTION IS THE FILE.** -/
theorem lookupPP_is_the_parse :
    (GadgetEnv.find gGadgets "lookupPP").map (·.body) = some lookupPPBody := rfl

theorem lookupPP_params :
    (GadgetEnv.find gGadgets "lookupPP").map (·.params)
      = some ["a", "W", "addrBase", "ppBase", "posBase", "posStride", "tOff", "cb"] := rfl

/-- ★ both calls carry the IDENTITY placement, so `elab_call_idM` is the arm that fires. -/
theorem lookupPP_maps_are_identity : (MapExpr.gen (GExpr.var "#i")).isId = true := rfl

/-- ★★ inlining `powerProduct` replaces its three parameters by LITERALS. -/
theorem pp_substE (A AB PB : Nat) :
    (ppLoopE (.var "k") (.var "addrBase") (.var "ppBase")).substE
        (["k", "addrBase", "ppBase"].zip [GExpr.lit A, GExpr.lit AB, GExpr.lit PB])
      = ppLoopE (.lit A) (.lit AB) (.lit PB) := rfl

/-- ★★ …and inlining `powerProductRelease` replaces its four. -/
theorem pprel_substE (A AB PB CB : Nat) :
    (FormalRV.Audit.Gidney2025.PPRelease.ppRelBody
        (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb")).substE
        (["k", "addrBase", "ppBase", "cb"].zip
          [GExpr.lit A, GExpr.lit AB, GExpr.lit PB, GExpr.lit CB])
      = FormalRV.Audit.Gidney2025.PPRelease.ppRelBody
          (.lit A) (.lit AB) (.lit PB) (.lit CB) := rfl


/-! ## §3.  ★★★★★★★ `lookupPP`'s WHOLE BODY LOWERS.

Fuel: the body is `seq call₁ (seq tbl call₂)`, so at `gf + 12` the first call's inlined body meets
`g25_pp_lower` at `(gf+4) + 6`, the table loop meets `tbl_loop_lower` at `(gf+6) + 4`, and the
second call's inlined body meets `pprel_body_lower` at `gf + 9`. -/

/-- the `powerProduct` stage, as a command. -/
noncomputable def ppCom (dim addrBase ppBase k : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X ppBase))
    (Com.useq (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))
      ((List.range (k - 1)).foldl
        (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip))

/-- the whole gadget, as a command: compute the power products, XOR the selected table rows into
the output band, release the power products. -/
noncomputable def lookupPPCom (dim a W addrBase ppBase posBase posStride tOff cb : Nat)
    (tanf : Nat → Nat) : BaseCom dim :=
  Com.useq (ppCom dim addrBase ppBase a)
    (Com.useq
      (FormalRV.Audit.Gidney2025.TableLoop.tblAllCom dim tanf tOff ppBase posBase posStride W
        (2 ^ a))
      (FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom dim a addrBase ppBase cb
        FormalRV.Audit.Gidney2025.PPRelease.lamCZ))

/-- ★★★★★★★ **THE PARSED `lookupPP` LOWERS TO `lookupPPCom`.**

Both calls are INLINED by the real elaborator (`elab_call_idM`), both callee bodies arrive with
their parameters replaced by literals, and the whole thing is lowered by the real `toBaseCom`.
Nothing is transcribed by hand: the only inputs are `lookupPP_is_the_parse`,
`g25_pp_is_the_parse` and `PPRelease.pprel_is_the_parse`, each a `rfl` against the file. -/
theorem lookupPP_lower (dim a W addrBase ppBase posBase posStride tOff cb gf : Nat)
    (aenv : ArrEnv) (env : VarEnv)
    (ha : (GExpr.var "a").eval env aenv = a)
    (hW : (GExpr.var "W").eval env aenv = W)
    (hab : (GExpr.var "addrBase").eval env aenv = addrBase)
    (hpb : (GExpr.var "ppBase").eval env aenv = ppBase)
    (hpo : (GExpr.var "posBase").eval env aenv = posBase)
    (hps : (GExpr.var "posStride").eval env aenv = posStride)
    (hto : (GExpr.var "tOff").eval env aenv = tOff)
    (hcb : (GExpr.var "cb").eval env aenv = cb) :
    (elabAt gGadgets aenv (gf + 12) env lookupPPBody).toBaseCom aenv dim env 0
      = some (lookupPPCom dim a W addrBase ppBase posBase posStride tOff cb
          (arrAt aenv "Tanf")) := by
  -- the two gadget definitions, read from the file
  obtain ⟨dpp, hdpp⟩ : ∃ d, GadgetEnv.find gGadgets "powerProduct" = some d := ⟨_, rfl⟩
  obtain ⟨drl, hdrl⟩ : ∃ d, GadgetEnv.find gGadgets "powerProductRelease" = some d := ⟨_, rfl⟩
  have hppBody : dpp.body = ppLoopE (.var "k") (.var "addrBase") (.var "ppBase") := by
    have h := g25_pp_is_the_parse; rw [hdpp] at h; exact Option.some.inj h
  have hppParams : dpp.params = ["k", "addrBase", "ppBase"] := by
    have h := g25_pp_params; rw [hdpp] at h; exact Option.some.inj h
  have hrlBody : drl.body = FormalRV.Audit.Gidney2025.PPRelease.ppRelBody
      (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb") := by
    have h := FormalRV.Audit.Gidney2025.PPRelease.pprel_is_the_parse
    rw [hdrl] at h; exact Option.some.inj h
  have hrlParams : drl.params = ["k", "addrBase", "ppBase", "cb"] := by
    have h := FormalRV.Audit.Gidney2025.PPRelease.pprel_params
    rw [hdrl] at h; exact Option.some.inj h
  rw [lookupPPBody, FormalRV.QParam.elab_seq]
  show _ = some (Com.useq _ _)
  refine toBaseCom_seq_some aenv dim env 0 _ _ _ _ ?_ ?_
  · -- STAGE 1: `powerProduct(a, addrBase, ppBase) @ id()`
    rw [FormalRV.QParam.elab_call_idM gGadgets aenv (gf + 10) env hdpp
        [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] lookupPP_maps_are_identity,
      hppBody, hppParams]
    show (elabAt gGadgets aenv (gf + 10) env
        ((ppLoopE (.var "k") (.var "addrBase") (.var "ppBase")).substE
          (["k", "addrBase", "ppBase"].zip
            [GExpr.lit ((GExpr.var "a").eval env aenv),
             GExpr.lit ((GExpr.var "addrBase").eval env aenv),
             GExpr.lit ((GExpr.var "ppBase").eval env aenv)]))).toBaseCom aenv dim env 0 = _
    rw [ha, hab, hpb, pp_substE]
    exact g25_pp_lower dim addrBase ppBase a (gf + 4) (.lit a) (.lit addrBase) (.lit ppBase)
      aenv env rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [FormalRV.QParam.elab_seq]
    show _ = some (Com.useq _ _)
    refine toBaseCom_seq_some aenv dim env 0 _ _ _ _ ?_ ?_
    · -- STAGE 2: the ANF table loop
      exact FormalRV.Audit.Gidney2025.TableLoop.tbl_loop_lower dim a tOff ppBase posBase posStride
        W (gf + 6) (.var "a") (.var "W") (.var "ppBase") (.var "posBase") (.var "posStride")
        (.var "tOff") aenv env env ha
        (fun x => by rw [eval_var_cons "W" "S" x env aenv rfl]; exact hW)
        (fun x y => by
          rw [eval_var_cons "tOff" "jOut" y _ aenv rfl, eval_var_cons "tOff" "S" x env aenv rfl]
          exact hto)
        (fun x y => by
          rw [eval_var_cons "ppBase" "jOut" y _ aenv rfl,
            eval_var_cons "ppBase" "S" x env aenv rfl]
          exact hpb)
        (fun x y => by
          rw [eval_var_cons "posBase" "jOut" y _ aenv rfl,
            eval_var_cons "posBase" "S" x env aenv rfl]
          exact hpo)
        (fun x y => by
          rw [eval_var_cons "posStride" "jOut" y _ aenv rfl,
            eval_var_cons "posStride" "S" x env aenv rfl]
          exact hps)
    · -- STAGE 3: `powerProductRelease(a, addrBase, ppBase, cb) @ id()`
      rw [FormalRV.QParam.elab_call_idM gGadgets aenv (gf + 9) env hdrl
          [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase", GExpr.var "cb"]
          lookupPP_maps_are_identity, hrlBody, hrlParams]
      show (elabAt gGadgets aenv (gf + 9) env
          ((FormalRV.Audit.Gidney2025.PPRelease.ppRelBody
              (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb")).substE
            (["k", "addrBase", "ppBase", "cb"].zip
              [GExpr.lit ((GExpr.var "a").eval env aenv),
               GExpr.lit ((GExpr.var "addrBase").eval env aenv),
               GExpr.lit ((GExpr.var "ppBase").eval env aenv),
               GExpr.lit ((GExpr.var "cb").eval env aenv)]))).toBaseCom aenv dim env 0 = _
      rw [ha, hab, hpb, hcb, pprel_substE]
      exact FormalRV.Audit.Gidney2025.PPRelease.pprel_body_lower dim a addrBase ppBase cb gf
        (.lit a) (.lit addrBase) (.lit ppBase) (.lit cb) aenv env env rfl rfl (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl)

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.eval_var_cons
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_is_the_parse
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_params
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_maps_are_identity
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.pp_substE
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.pprel_substE
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_lower


/-! ## §4.  THE TWO PURE STAGES FRAME THE RECORD REGISTER.

`MxLC_pure_seq` composes a PURE prefix onto a measured block, and its one side condition is that
the prefix `Frames Bw` — it must not touch anything at or above the record band's floor.  Both
prefixes here touch only wires below `ppBase + 2^a`, and every bound comes from the block's own
`requires` (`posBase + posStride*W ≤ addrBase ∧ addrBase + a ≤ ppBase`). -/

theorem update_read_ne (g : BasisFn) (s : Nat) (b : Bool) (r : Nat) (h : r ≠ s) :
    update g s b r = g r := by
  show (if r = s then b else g r) = g r
  rw [if_neg h]

/-- ★ a map that writes ONE wire below `Bw`, from a value that only reads wires below `Bw`. -/
theorem Frames_write (Bw w : Nat) (val : BasisFn → Bool) (hw : w < Bw)
    (hval : ∀ (g : BasisFn) (s : Nat) (b : Bool), Bw ≤ s → val (update g s b) = val g) :
    Frames Bw (fun g => update g w (val g)) := by
  intro g s b hs
  show update (update g s b) w (val (update g s b)) = update (update g w (val g)) s b
  rw [hval g s b hs]
  exact update_comm g s w b (val g) (by omega)

theorem Frames_comp {Bw : Nat} {F G : BasisFn → BasisFn} (hF : Frames Bw F) (hG : Frames Bw G) :
    Frames Bw (fun g => G (F g)) := by
  intro g s b hs
  show G (F (update g s b)) = update (G (F g)) s b
  rw [hF g s b hs, hG (F g) s b hs]

theorem Frames_foldl (Bw : Nat) (act : Nat → BasisFn → BasisFn) (m : Nat)
    (h : ∀ i, i < m → Frames Bw (act i)) :
    Frames Bw (fun g => (List.range m).foldl (fun h i => act i h) g) := by
  intro g s b hs
  show (List.range m).foldl (fun h i => act i h) (update g s b)
      = update ((List.range m).foldl (fun h i => act i h) g) s b
  rw [← FormalRV.Audit.Gidney2025.TableLoop.actFold_eq_foldl act m (update g s b),
    ← FormalRV.Audit.Gidney2025.TableLoop.actFold_eq_foldl act m g]
  exact FormalRV.Audit.Gidney2025.PPRelease.Frames_actFold m h g s b hs

/-! ### §4a.  `powerProduct`'s act. -/

theorem Frames_ppInnerAct (Bw addrBase ppBase i s : Nat)
    (h1 : ppBase + (1 + s) + 2 ^ i < Bw) (h3 : addrBase + i < Bw) :
    Frames Bw (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppInnerAct addrBase ppBase i s) := by
  have h2 : ppBase + (1 + s) < Bw := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1
  refine Frames_write Bw _ _ h1 (fun g t b ht => ?_)
  rw [update_read_ne _ _ _ _ (show ppBase + (1 + s) + 2 ^ i ≠ t by omega),
    update_read_ne _ _ _ _ (show ppBase + (1 + s) ≠ t by omega),
    update_read_ne _ _ _ _ (show addrBase + i ≠ t by omega)]

theorem Frames_ppOuterAct (Bw addrBase ppBase k t : Nat) (hik : 1 + t < k)
    (hsep : addrBase + k ≤ ppBase) (hBw : ppBase + 2 ^ k ≤ Bw) :
    Frames Bw (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOuterAct addrBase ppBase t) := by
  have hpow : (2 : Nat) ^ (1 + t) + 2 ^ (1 + t) ≤ 2 ^ k := by
    have : (2:Nat) ^ (1 + t) * 2 ≤ 2 ^ k := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hone : (1 : Nat) ≤ 2 ^ (1 + t) := Nat.one_le_two_pow
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOuterAct
  refine Frames_comp (Bw := Bw)
    (F := fun g => update g (ppBase + 2 ^ (1 + t))
      (xor (g (ppBase + 2 ^ (1 + t))) (g (addrBase + (1 + t)))))
    (G := fun h => (List.range (2 ^ (1 + t) - 1)).foldl
      (fun g s => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppInnerAct addrBase ppBase
        (1 + t) s g) h) ?_ ?_
  · refine Frames_write Bw _ _ (by omega) (fun g u b hu => ?_)
    rw [update_read_ne _ _ _ _ (show ppBase + 2 ^ (1 + t) ≠ u by omega),
      update_read_ne _ _ _ _ (show addrBase + (1 + t) ≠ u by omega)]
  · refine Frames_foldl Bw _ (2 ^ (1 + t) - 1) (fun s hs => ?_)
    exact Frames_ppInnerAct Bw addrBase ppBase (1 + t) s (by omega) (by omega)

theorem Frames_ppFold (Bw addrBase ppBase k m : Nat) (hm : m ≤ k - 1) (hk : 0 < k)
    (hsep : addrBase + k ≤ ppBase) (hBw : ppBase + 2 ^ k ≤ Bw) :
    Frames Bw (fun g =>
      FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold addrBase ppBase m g) := by
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold
  exact Frames_foldl Bw _ m
    (fun t ht => Frames_ppOuterAct Bw addrBase ppBase k t (by omega) hsep hBw)

theorem Frames_ppPrefixAct (Bw addrBase ppBase k : Nat) (hk : 0 < k)
    (hsep : addrBase + k ≤ ppBase) (hBw : ppBase + 2 ^ k ≤ Bw) :
    Frames Bw (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase) := by
  have h1 : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct
  refine Frames_comp (Bw := Bw) (F := fun g => update g ppBase (!g ppBase))
    (G := fun h => update h (ppBase + 1) (xor (h (ppBase + 1)) (h addrBase))) ?_ ?_
  · refine Frames_write Bw _ _ (by omega) (fun g u b hu => ?_)
    rw [update_read_ne _ _ _ _ (show ppBase ≠ u by omega)]
  · refine Frames_write Bw _ _ (by omega) (fun g u b hu => ?_)
    rw [update_read_ne _ _ _ _ (show ppBase + 1 ≠ u by omega),
      update_read_ne _ _ _ _ (show addrBase ≠ u by omega)]

/-! ### §4b.  the table loop's act. -/

theorem Frames_tblInner (Bw : Nat) (tanf : Nat → Nat) (tOff ppBase posBase posStride S j : Nat)
    (hw : posBase + posStride * j < Bw) (hr : ppBase + S < Bw) :
    Frames Bw (FormalRV.Audit.Gidney2025.TableLoop.tblInner tanf tOff ppBase posBase posStride
      S j) := by
  by_cases hb : FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff S j
  · have hunf : FormalRV.Audit.Gidney2025.TableLoop.tblInner tanf tOff ppBase posBase posStride S j
        = fun g => update g (posBase + posStride * j)
            (xor (g (posBase + posStride * j)) (g (ppBase + S))) := by
      funext g
      show (if FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff S j then _ else g) = _
      rw [if_pos hb]
    rw [hunf]
    refine Frames_write Bw _ _ hw (fun g u b hu => ?_)
    rw [update_read_ne _ _ _ _ (show posBase + posStride * j ≠ u by omega),
      update_read_ne _ _ _ _ (show ppBase + S ≠ u by omega)]
  · have hunf : FormalRV.Audit.Gidney2025.TableLoop.tblInner tanf tOff ppBase posBase posStride S j
        = fun g => g := by
      funext g
      show (if FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff S j then _ else g) = _
      rw [if_neg hb]
    rw [hunf]
    intro g s b _; rfl

theorem Frames_tblOuter (Bw : Nat) (tanf : Nat → Nat) (tOff ppBase posBase posStride W S : Nat)
    (hstride : 0 < posStride) (hsep : posBase + posStride * W ≤ ppBase) (hr : ppBase + S < Bw) :
    Frames Bw (FormalRV.Audit.Gidney2025.TableLoop.tblOuter tanf tOff ppBase posBase posStride
      W S) := by
  refine Frames_foldl Bw _ W (fun j hj => ?_)
  have hlt : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hj hstride
  exact Frames_tblInner Bw tanf tOff ppBase posBase posStride S j (by omega) hr

theorem Frames_tblAll (Bw : Nat) (tanf : Nat → Nat) (tOff ppBase posBase posStride W A : Nat)
    (hstride : 0 < posStride) (hsep : posBase + posStride * W ≤ ppBase) (hA : ppBase + A ≤ Bw) :
    Frames Bw (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride
      W A) :=
  Frames_foldl Bw _ A (fun S hS =>
    Frames_tblOuter Bw tanf tOff ppBase posBase posStride W S hstride hsep (by omega))

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_write
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_comp
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_foldl
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_ppInnerAct
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_ppOuterAct
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_ppFold
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_ppPrefixAct
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_tblInner
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_tblOuter
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_tblAll


/-! ## §5.  ★★★★★★★★ THE WHOLE GADGET, AS ONE `MxLC`.

Two UNITARY stages then a MEASURED one, composed by `MxLC_pure_seq` twice.  Its side condition is
`Frames (ppBase + 2^a)`, and the hypothesis that makes it available — `ppBase + 2^a ≤ cb` — is a
conjunct of `lookupPP`'s own `requires` in `70_Gidney2025.prog`.  ⚠ IT WAS ADDED THERE FOR THIS
PROOF rather than assumed here; see the comment block above the `spec` in the artifact. -/

/-- `powerProduct`'s basis act (GE2021's lane, reused verbatim). -/
noncomputable def ppAct (a addrBase ppBase : Nat) : BasisFn → BasisFn :=
  fun f => ppFold addrBase ppBase (a - 1) (ppPrefixAct addrBase ppBase f)

/-- `powerProductRelease`'s basis act. -/
noncomputable def relAct (a addrBase ppBase : Nat) : BasisFn → BasisFn :=
  fun f => FormalRV.Audit.Gidney2025.PPRelease.relUndoAll a addrBase ppBase
    (FormalRV.Audit.Gidney2025.PPRelease.actFold
      (FormalRV.Audit.Gidney2025.PPRelease.relInnerAct ppBase a) a f)

/-- …and the whole gadget's. -/
noncomputable def lookupPPAct (a W addrBase ppBase posBase posStride tOff : Nat)
    (tanf : Nat → Nat) : BasisFn → BasisFn :=
  fun f => relAct a addrBase ppBase
    (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W (2 ^ a)
      (ppAct a addrBase ppBase f))

/-- ★ the two unitary prefixes together frame the record register. -/
theorem Frames_ppAct (a addrBase ppBase : Nat) (ha : 0 < a) (hsep : addrBase + a ≤ ppBase) :
    Frames (ppBase + 2 ^ a) (ppAct a addrBase ppBase) := by
  unfold ppAct
  exact Frames_comp (Bw := ppBase + 2 ^ a)
    (F := FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase)
    (G := fun g => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold addrBase ppBase (a - 1) g)
    (Frames_ppPrefixAct (ppBase + 2 ^ a) addrBase ppBase a ha hsep (le_refl _))
    (Frames_ppFold (ppBase + 2 ^ a) addrBase ppBase a (a - 1) (le_refl _) ha hsep (le_refl _))

/-- ★★★★★★★★ **`lookupPP` IS A MEASURED BLOCK OWNING EXACTLY `2^a - a - 1` RECORD BITS, AND ITS
QUBIT REGISTER LANDS ON `lookupPPAct`.**

Every hypothesis is a conjunct of the block's own `requires`. -/
theorem MxLC_lookupPP (dim a W addrBase ppBase posBase posStride tOff cb : Nat)
    (tanf : Nat → Nat)
    (ha : 0 < a) (hstride : 0 < posStride)
    (hsep1 : posBase + posStride * W ≤ addrBase) (hsep2 : addrBase + a ≤ ppBase)
    (hdim : ppBase + 2 ^ a ≤ dim) (hcbd : cb + (2 ^ a - a - 1) ≤ dim)
    (hcb : ppBase + 2 ^ a ≤ cb) :
    MxLC dim cb (2 ^ a - a - 1)
      (lookupPPCom dim a W addrBase ppBase posBase posStride tOff cb tanf)
      (lookupPPAct a W addrBase ppBase posBase posStride tOff tanf) := by
  have hsep : posBase + posStride * W ≤ ppBase := by omega
  -- stage 3, from `PPReleaseCell` + `relBandWidth`
  have hrel := FormalRV.Audit.Gidney2025.PPRelease.MxLC_ppRelease dim a addrBase ppBase cb
    FormalRV.Audit.Gidney2025.PPRelease.lamCZ hdim hsep2 hcb hcbd
  rw [FormalRV.Audit.Gidney2025.PPRelease.relBandWidth a] at hrel
  -- stage 2 onto stage 3
  have h23 := MxLC_pure_seq (ppBase + 2 ^ a) cb (2 ^ a - a - 1)
    (FormalRV.Audit.Gidney2025.TableLoop.tblAllCom dim tanf tOff ppBase posBase posStride W (2 ^ a))
    (FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom dim a addrBase ppBase cb
      FormalRV.Audit.Gidney2025.PPRelease.lamCZ)
    (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W (2 ^ a))
    (relAct a addrBase ppBase) hcb
    (fun f => FormalRV.Audit.Gidney2025.TableLoop.tblAllCom_pure dim tanf tOff ppBase posBase
      posStride W (2 ^ a) hstride hsep hdim f)
    hrel
    (Frames_tblAll (ppBase + 2 ^ a) tanf tOff ppBase posBase posStride W (2 ^ a) hstride hsep
      (le_refl _))
  -- stage 1 onto that
  exact MxLC_pure_seq (ppBase + 2 ^ a) cb (2 ^ a - a - 1) (ppCom dim addrBase ppBase a) _
    (ppAct a addrBase ppBase) _ hcb
    (fun f => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWhole_basis dim addrBase ppBase a
      ha hsep2 hdim f)
    h23 (Frames_ppAct a addrBase ppBase ha hsep2)

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.Frames_ppAct
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.MxLC_lookupPP

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.g25_pp_is_the_parse
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.g25_pp_params
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.g25_pp_inner_lower
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.g25_pp_outer_lower
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.g25_pp_lower

end FormalRV.Audit.Gidney2025.LookupPP
