/-
  Exercise.Spec.MeasAdderStructure — THE STRUCTURAL COLUMN OF `Exercise/Spec/MeasAdder.lean`.

  Discharges TWO of the ten hypotheses of `measAdderSpec`:
    * `hLoopsLive` — `measAdder_loopsLive_holds`
    * `hLowers`    — `measAdder_lowers_holds`
  via the Layer-1 fact both rest on, `measAdderProg_elab_isGround`.

  Mirrors `Exercise/Spec/DJ.lean` §12.1–§12.2 one-for-one: one `*_defines` +
  one `*_elab_isGround` + one `*_elab_lowers` per gadget in `measAdder`'s call
  closure, composed with `FormalRV.Lang.isGround_unrollAsc` and `Exercise/Spec/Norm.lean`'s
  `lower_*` introduction rules.  Nothing here evaluates `n`, `cb` or `dim`.
-/
import Exercise.Spec.MeasAdder

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Exercise.Spec.MeasAdder

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Lang (elabAt)
open Exercise.Programs (measAdder)

-- ⚠ A `theorem SENTINEL : (1:Nat) = 2 := rfl` sat here for every verification run of this
-- file and ERRORED every time; it is removed only so the shipped file is EXIT=0.

/-! ## §S0. THE PROGRAM, AND THREE GENERIC HELPERS -/

/-- `measAdder` IS the one call, at the identity placement. -/
theorem measAdder_is_the_call :
    measAdder = Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM := rfl

/-- A compile-time branch is ground when both arms are.  Generic in the (decidable) predicate:
    the branch is never evaluated, so this is what keeps §S2 ∀-parametric. -/
private theorem ite_ground {p : Prop} [Decidable p] {a b : Circ}
    (ha : FormalRV.Lang.isGround a = true) (hb : FormalRV.Lang.isGround b = true) :
    FormalRV.Lang.isGround (if p then a else b) = true := by
  by_cases h : p
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

/-- …and it lowers when both arms do. -/
private theorem ite_lower {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat}
    {p : Prop} [Decidable p] {a b : Circ}
    (ha : (a.toBaseCom aenv dim env off).isSome = true)
    (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ((if p then a else b).toBaseCom aenv dim env off).isSome = true := by
  by_cases h : p
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

/-- A `CCX` lowers to ONE `embedU` leaf — the named, `n`-independent witness that makes
    `0 < comOps` true rather than merely non-refuted. -/
private theorem lower_CCX_ops {dim : Nat} (aenv : ArrEnv) (a b c : GExpr) (env : VarEnv)
    (off : Nat) :
    ∃ C : BaseCom dim, (Circ.CCX a b c).toBaseCom aenv dim env off = some C ∧ 0 < comOps C := by
  refine ⟨_, rfl, ?_⟩
  simp only [comOps]
  omega

/-- `0 < comOps` travels through a `.seq` from EITHER side: the two shapes the composition uses. -/
private theorem lower_seq_ops_left {dim : Nat} {aenv : ArrEnv} {a b : Circ} {env : VarEnv}
    {off : Nat}
    (ha : ∃ Ca : BaseCom dim, a.toBaseCom aenv dim env off = some Ca ∧ 0 < comOps Ca)
    (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ∃ C : BaseCom dim, (a ⨾ b).toBaseCom aenv dim env off = some C ∧ 0 < comOps C := by
  obtain ⟨Ca, ha', hpos⟩ := ha
  obtain ⟨Cb, hb'⟩ := Option.isSome_iff_exists.mp hb
  refine ⟨_, lower_seq_eq aenv ha' hb', ?_⟩
  simp only [comOps]
  omega

private theorem lower_seq_ops_right {dim : Nat} {aenv : ArrEnv} {a b : Circ} {env : VarEnv}
    {off : Nat}
    (ha : (a.toBaseCom aenv dim env off).isSome = true)
    (hb : ∃ Cb : BaseCom dim, b.toBaseCom aenv dim env off = some Cb ∧ 0 < comOps Cb) :
    ∃ C : BaseCom dim, (a ⨾ b).toBaseCom aenv dim env off = some C ∧ 0 < comOps C := by
  obtain ⟨Ca, ha'⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨Cb, hb', hpos⟩ := hb
  refine ⟨_, lower_seq_eq aenv ha' hb', ?_⟩
  simp only [comOps]
  omega

/-! ## §S1. THE ELEVEN GADGETS OF `measAdder`'s CALL CLOSURE, DOC-INSENSITIVELY

⚠ `GadgetDef` carries `doc : String`, so a `genv.find nm = some ⟨…⟩` equation is prose-sensitive
and a docstring edit breaks the build.  The `∃ d, find = some d ∧ d.params = … ∧ d.body = …` shape
(`DJ.lean:930`) is the one to use, and this is it.

⚠ `v`, `n0`–`n3`, `gc`, `nz` and `measANDNRelease` are `private def`s of
`FormalRV.Shor.Program.GidneyPrograms`, so the bodies are spelled out here in raw constructors.
`Circ.CZ r t` is written as `Circ.ctrl r (Circ.Rz t (.lit 0))` — its definition
(`GateLang.lean:429`) — because that is the shape `Norm.lean`'s `ctrlFree` refuses and
`lower_ctrl_Rz` accepts.

⚠⚠ **2026-08-18 — THE THREE REVERSE-PASS TRANSCRIPTIONS CARRY A RECORD SLOT NOW, AND THAT IS A
CONTENT CHANGE, NOT A RE-INDENT.**  `GateLangLower` used to DISCARD `Circ.measure`'s second index,
so `measANDNRelease r t c` measured the carry INTO ITSELF and the three bodies below read
`measure (3i+2) (3i+2) ⨾ cif (3i+2) …` (and `measure 2 2 ⨾ cif 2 …` in the first cell).  The
lowering now honours the index and the cell is `measANDNRelease r t c s`
(`GidneyPrograms.lean:145`) with `s = cb + i` for the last/interior cells and `s = cb` for the
first (`GidneyPrograms.lean:249-250/258-259/264`).  So the bodies below are
`measure (3i+2) (cb+i) ⨾ cif (cb+i) …` and `measure 2 cb ⨾ cif cb …`.
★ These are `rfl` equations against the SHIPPED `genv`, so they cannot be adjusted to fit: a
transcription that named the old slot is exactly what failed to compile, and the three failures
were the whole of the breakage on this lane.
★ NOTHING ELSE MOVED.  The fuel budgets (`+4`/`+5`/`+8`/`+10`/`+11`/`+12`/`+16`/`+19`) are
unchanged, because `measure q s` and `measure q q` have the same constructor DEPTH; the negative
control `measAdder_elab_is_not_ground_at_18` still holds by `rfl`, so `19` is still the measured
floor and not slack.  `cb` is a `.var`, so §S2/§S4 remain ∀-parametric in it — no `cb` is
evaluated anywhere in this file. -/

theorem gidneyFirst_defines :
    ∃ d : GadgetDef, genv.find "gidneyFirst" = some d
      ∧ d.params = ([] : List String)
      ∧ d.body = ((Circ.CCX (.lit 0) (.lit 1) (.lit 2) ⨾ Circ.CX (.lit 2) (.lit 3))
                    ⨾ Circ.CX (.lit 2) (.lit 4)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyInterior_defines :
    ∃ d : GadgetDef, genv.find "gidneyInterior" = some d
      ∧ d.params = ["i"]
      ∧ d.body =
          (((Circ.CCX (GExpr.mul (.lit 3) (.var "i"))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
               ⨾ Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                         (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              ⨾ Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                        (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))))
             ⨾ Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1)))
                                  (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyLast_defines :
    ∃ d : GadgetDef, genv.find "gidneyLast" = some d
      ∧ d.params = ["i"]
      ∧ d.body =
          (Circ.CCX (GExpr.mul (.lit 3) (.var "i"))
                    (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                    (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
             ⨾ Circ.ite (GPred.nonzero (.var "i"))
                 (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                          (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
                 Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyForwardProp_defines :
    ∃ d : GadgetDef, genv.find "gidneyForwardProp" = some d
      ∧ d.params = ["m"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "m")
            (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
              (Circ.call "gidneyFirst" [] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyForward_defines :
    ∃ d : GadgetDef, genv.find "gidneyForward" = some d
      ∧ d.params = ["n"]
      ∧ d.body =
          (Circ.call "gidneyForwardProp" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM
             ⨾ Circ.call "gidneyLast" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

theorem finalCxCascade_defines :
    ∃ d : GadgetDef, genv.find "finalCxCascade" = some d
      ∧ d.params = ["n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                     (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasLastRev_defines :
    ∃ d : GadgetDef, genv.find "gidneyMeasLastRev" = some d
      ∧ d.params = ["i", "cb"]
      ∧ d.body =
          (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              Circ.skip
            ⨾ (Circ.H (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
               ⨾ (Circ.measure (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                               (GExpr.add (.var "cb") (.var "i"))
                  ⨾ Circ.cif (GExpr.add (.var "cb") (.var "i"))
                      ((Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                          ⨾ (Circ.ctrl (GExpr.mul (.lit 3) (.var "i"))
                               (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                                        (.lit 0))
                             ⨾ Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
                       ⨾ Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasInteriorRev_defines :
    ∃ d : GadgetDef, genv.find "gidneyMeasInteriorRev" = some d
      ∧ d.params = ["i", "cb"]
      ∧ d.body =
          (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                   (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))) (.lit 1))
            ⨾ (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                       (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1)))
               ⨾ (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                          (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                  ⨾ (Circ.H (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                     ⨾ (Circ.measure (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                                     (GExpr.add (.var "cb") (.var "i"))
                        ⨾ Circ.cif (GExpr.add (.var "cb") (.var "i"))
                            ((Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                                ⨾ (Circ.ctrl (GExpr.mul (.lit 3) (.var "i"))
                                     (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                                              (.lit 0))
                                   ⨾ Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
                             ⨾ Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasFirstRev_defines :
    ∃ d : GadgetDef, genv.find "gidneyMeasFirstRev" = some d
      ∧ d.params = ["cb"]
      ∧ d.body =
          (Circ.CX (.lit 2) (.lit 4)
            ⨾ (Circ.CX (.lit 2) (.lit 3)
               ⨾ (Circ.H (.lit 2)
                  ⨾ (Circ.measure (.lit 2) (.var "cb")
                     ⨾ Circ.cif (.var "cb")
                         ((Circ.X (.lit 1)
                             ⨾ (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))
                                ⨾ Circ.X (.lit 1)))
                          ⨾ Circ.X (.lit 2)))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasReverse_defines :
    ∃ d : GadgetDef, genv.find "gidneyMeasReverse" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          (Circ.call "gidneyMeasLastRev" [GExpr.sub (.var "n") (.lit 1), .var "cb"] MapExpr.idM
            ⨾ (Circ.forRange "k" (.lit 0) (GExpr.sub (.var "n") (.lit 2))
                 (Circ.call "gidneyMeasInteriorRev"
                   [GExpr.sub (GExpr.sub (.var "n") (.lit 2)) (.var "k"), .var "cb"] MapExpr.idM)
               ⨾ Circ.call "gidneyMeasFirstRev" [.var "cb"] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyAddMeasured_defines :
    ∃ d : GadgetDef, genv.find "gidneyAddMeasured" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          (Circ.call "gidneyForward" [.var "n"] MapExpr.idM
            ⨾ (Circ.call "finalCxCascade" [.var "n"] MapExpr.idM
               ⨾ Circ.call "gidneyMeasReverse" [.var "n", .var "cb"] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## §S2. GROUNDNESS — the Layer-1 half, at ABSTRACT `n`, `cb`, `env`, `aenv`, fuel

`Circ.toBaseCom` returns `none` on any surviving `.call`, `.ite`, `forRange*` or `.inv`, so the
FIRST thing `lowers` needs is that elaboration has removed all four — which is `isGround`.

★ SEVEN of the eleven gadget bodies are CALL-FREE, so `FormalRV.Lang.ground_of_elab` — the repo's
own groundness theorem, whose only hypotheses are `hasCall = false` and `depth ≤ fuel` — discharges
them WHOLE, `ite` arms and release cell included.  Only the four that call (`gidneyAddMeasured`,
`gidneyForward`, `gidneyForwardProp`, `gidneyMeasReverse`) need the structural walk, and there the
loops go through `isGround_unrollAsc` at an ABSTRACT trip count.

⚠ THE FUEL IS A SHAPE, AND EVERY LEVEL IS FORCED: at fuel `0` elaboration is the IDENTITY
(`elab_fuel_zero`), so dropping a level does not make a lemma harder to prove — it makes it FALSE.
The per-gadget budgets below are `1 + depth(body)` for a leaf and `1 + (structure)` for a caller;
they compose to `19`, which is exactly the measured floor recorded at `elabFuel`
(`MeasAdder.lean:214`: floor `15` at `n ≤ 2`, `19` at `n ≥ 3`).  `elabFuel = 24 = 5 + 19`. -/

theorem gidneyFirst_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 4) env (Circ.call "gidneyFirst" args m)) = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 3 + 1) env (Circ.call "gidneyFirst" args m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) env hfind args hm, hbody]
  refine FormalRV.Lang.ground_of_elab genv aenv _ rfl _ ?_ env
  rw [FormalRV.Lang.depth_substE]
  exact Nat.le_add_left _ _

theorem gidneyInterior_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 5) env (Circ.call "gidneyInterior" args m)) = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyInterior_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 4 + 1) env (Circ.call "gidneyInterior" args m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) env hfind args hm, hbody]
  refine FormalRV.Lang.ground_of_elab genv aenv _ rfl _ ?_ env
  rw [FormalRV.Lang.depth_substE]
  exact Nat.le_add_left _ _

theorem gidneyLast_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 4) env (Circ.call "gidneyLast" args m)) = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyLast_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 3 + 1) env (Circ.call "gidneyLast" args m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) env hfind args hm, hbody]
  refine FormalRV.Lang.ground_of_elab genv aenv _ rfl _ ?_ env
  rw [FormalRV.Lang.depth_substE]
  exact Nat.le_add_left _ _

theorem finalCxCascade_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 3) env (Circ.call "finalCxCascade" args m)) = true := by
  obtain ⟨d, hfind, _, hbody⟩ := finalCxCascade_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 2 + 1) env (Circ.call "finalCxCascade" args m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) env hfind args hm, hbody]
  refine FormalRV.Lang.ground_of_elab genv aenv _ rfl _ ?_ env
  rw [FormalRV.Lang.depth_substE]
  exact Nat.le_add_left _ _

theorem gidneyMeasLastRev_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 10) env (Circ.call "gidneyMeasLastRev" args m)) = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasLastRev_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 9 + 1) env (Circ.call "gidneyMeasLastRev" args m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) env hfind args hm, hbody]
  refine FormalRV.Lang.ground_of_elab genv aenv _ rfl _ ?_ env
  rw [FormalRV.Lang.depth_substE]
  exact Nat.le_add_left _ _

theorem gidneyMeasInteriorRev_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 12) env (Circ.call "gidneyMeasInteriorRev" args m)) = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasInteriorRev_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 11 + 1) env (Circ.call "gidneyMeasInteriorRev" args m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) env hfind args hm, hbody]
  refine FormalRV.Lang.ground_of_elab genv aenv _ rfl _ ?_ env
  rw [FormalRV.Lang.depth_substE]
  exact Nat.le_add_left _ _

theorem gidneyMeasFirstRev_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 11) env (Circ.call "gidneyMeasFirstRev" args m)) = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 10 + 1) env (Circ.call "gidneyMeasFirstRev" args m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) env hfind args hm, hbody]
  refine FormalRV.Lang.ground_of_elab genv aenv _ rfl _ ?_ env
  rw [FormalRV.Lang.depth_substE]
  exact Nat.le_add_left _ _

/-- **★ THE FORWARD PROPAGATION LOOP ELABORATES GROUND**, ∀ trip count, ∀ fuel ≥ 8.

    One `forRange` whose body is an `ite` ON THE BINDER, and whose BOTH ARMS ARE CALLS — one level
    harder than DJ's oracle, whose arms are leaves.  The `ite` is resolved AT ELABORATION, so each
    cell is a fully inlined `gidneyInterior i` or `gidneyFirst`; `isGround_unrollAsc` then lifts
    that to the whole unrolling at an ABSTRACT trip count. -/
theorem gidneyForwardProp_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (mE : GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 8) env (Circ.call "gidneyForwardProp" [mE] m)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 7 + 1) env (Circ.call "gidneyForwardProp" [mE] m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) env hfind [mE] hm, hparams, hbody,
    show f + 7 = f+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  refine FormalRV.Lang.isGround_unrollAsc (fun k => ?_) _
  simp only [FormalRV.Lang.elab_ite]
  refine ite_ground ?_ ?_
  · exact gidneyInterior_elab_isGround aenv _ f _ _ rfl
  · exact gidneyFirst_elab_isGround aenv _ (f + 1) _ _ rfl

theorem gidneyForward_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 10) env (Circ.call "gidneyForward" [nE] m)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 9 + 1) env (Circ.call "gidneyForward" [nE] m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) env hfind [nE] hm, hparams, hbody,
    show f + 9 = f+1+1+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_seq]
  simp only [FormalRV.Lang.isGround, Bool.and_eq_true]
  exact ⟨gidneyForwardProp_elab_isGround aenv env f _ _ rfl,
         gidneyLast_elab_isGround aenv env (f + 4) _ _ rfl⟩

theorem gidneyMeasReverse_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    FormalRV.Lang.isGround
      (elabAt genv aenv (f + 16) env (Circ.call "gidneyMeasReverse" [nE, cbE] m)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 15 + 1) env (Circ.call "gidneyMeasReverse" [nE, cbE] m)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) env hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_seq,
    FormalRV.Lang.elab_forRange]
  simp only [FormalRV.Lang.isGround, Bool.and_eq_true]
  refine ⟨gidneyMeasLastRev_elab_isGround aenv env (f + 4) _ _ rfl, ?_,
          gidneyMeasFirstRev_elab_isGround aenv env (f + 2) _ _ rfl⟩
  refine FormalRV.Lang.isGround_unrollAsc (fun k => ?_) _
  exact gidneyMeasInteriorRev_elab_isGround aenv _ f _ _ rfl

/-- **★★★★★ THE WHOLE MEASURED ADDER ELABORATES GROUND — ∀ `n`, ∀ `cb`, ∀ `env`, ∀ fuel ≥ 19.**

    This is the Layer-1 half of `measAdderSpec`'s `hLowers`: without it there is no `BaseCom` for
    `measAdder_S`, `measAdder_A` or `measAdder_N_*` to be about.  ⚠ Nothing here evaluates `n` or
    `cb` — the three loops are handled at an abstract trip count and the two compile-time `ite`s by
    the generic `ite_ground`, so it is a ∀-width statement and not a measurement at one size.

    ⚠ NINETEEN fuel levels, and the bound is TIGHT IN SHAPE: `19 = 1` (the `gidneyAddMeasured`
    call) `+ 2` (its two `.seq` nodes) `+ 16` (the reverse pass, the deepest of the three
    components).  It reproduces `MeasAdder.lean`'s MEASURED floor of `19` at `n ≥ 3` exactly, from
    the definition rather than from a `#guard`. -/
theorem measAdderProg_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) :
    FormalRV.Lang.isGround (elabAt genv aenv (f + 19) env measAdder) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  rw [measAdder_is_the_call]
  show FormalRV.Lang.isGround
    (elabAt genv aenv (f + 18 + 1) env
      (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) env hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_seq]
  simp only [FormalRV.Lang.isGround, Bool.and_eq_true]
  exact ⟨gidneyForward_elab_isGround aenv env (f + 7) _ _ rfl,
         finalCxCascade_elab_isGround aenv env (f + 13) _ _ rfl,
         gidneyMeasReverse_elab_isGround aenv env f _ _ _ rfl⟩

/-! ## §S3. `hLoopsLive` — ONE LINE, AND HONESTLY VACUOUS -/

/-- **★ DISCHARGED — `measAdderSpec`'s `hLoopsLive`.**  Immediate from
    `measAdderProg_elab_isGround` and `Norm.lean`'s `loopsRun_of_isGround`:
    `elabFuel = 24 = 5 + 19`, so the elaborate is ground and a ground circuit has no loop to run.

    ⚠⚠ AND THAT IS EXACTLY WHY THE FIELD IS VACUOUS — the same finding `DJ.lean:1044` records for
    `dj_loopsLive_holds`, and the same one `MeasAdder.lean:727-735` already states in prose.  The
    proof never mentions `n`, never uses `hw`, and would go through verbatim at `n = 0`.  It is
    BOOKKEEPING, not a guard.

    ★ WORSE HERE THAN IN DJ, AND WORTH SAYING: DJ carries a SECOND, non-vacuous field
    `DJObligations.loopsLiveSource` on the SOURCE program, where the `forRange`s still exist.
    `measAdderSpec` has NO source-side field, so on this lane nothing at all constrains the trip
    counts — and on the object that does keep loops symbolic (`Circ.pevalAt genv [] [] rFuel
    measAdder`) `loopsRun` is FALSE at `n = 2`, because the interior loop is genuinely empty there
    (`MeasAdder.lean` §7).  Repairing that is a change to `Exercise/Spec/Norm.lean`'s record, not
    to this file, and this docstring is the honest statement of the gap, not its concealment. -/
theorem measAdder_loopsLive_holds (dim : Nat) (env : VarEnv) (_hw : measAdder_W dim env) :
    loopsRun [] env (elabProg env) = true :=
  loopsRun_of_isGround _ (measAdderProg_elab_isGround [] env 5) [] env


/-! ## §S4. `lowers` — BY COMPOSITION, using `Norm.lean` §1b.2's introduction rules

Each component below is one line: state which rule fires.

⚠ **TWO ENVIRONMENTS, AND THEY ARE NOT THE SAME ONE.**  Every lemma here carries `eenv` (the
ELABORATION environment, which a `forRange` extends with its binder) and `lenv` (the LOWERING
environment, which it does not — `Circ.toBaseCom` is applied to the OUTER `env` at every cell,
`GateLangLower.lean:161`).  Collapsing them to one `env` type-checks at the top level and then
fails to unify inside any loop; that is a real property of the two arrows, not a presentation
choice, and it is why `lower_unrollAsc` quantifies the cells over `g k` and not over the env.

⚠⚠ **`toBaseCom_isSome_of_comReady_ctrlFree` DOES NOT APPLY ON THIS LANE, AND THE OBSTRUCTION IS
REAL.**  Gidney's release is an X-BASIS measured AND-uncompute whose fixup contains
`Circ.CZ r t = Circ.ctrl r (Circ.Rz t (.lit 0))` — a controlled PHASE.  `Norm.lean`'s `ctrlFree`
refuses EVERY `.ctrl` node (`Norm.lean:168`), so `ctrlFree (elabProg env) = false` while
`comReady (elabProg env) = true`, and `Norm.lean:245`'s hypothesis is unsatisfiable here.

★ The refusal is `ctrlFree`'s, NOT the lowering's: `Circ.toBaseCom`'s `.ctrl q (.Rz t k)` arm
(`GateLangLower.lean:105`) PRECEDES the general `.ctrl` arm and always succeeds, which is why
`Norm.lean:625`'s `lower_ctrl_Rz` is a bare `rfl` with no side condition.  Grover records the same
finding as a compiled theorem
(`Exercise.Spec.Grover.ctrlFree_refuses_a_shape_the_lowering_always_accepts`, `Grover.lean:1003`).
So the route here is Grover §11's: `lower_ctrl_Rz` at each `Circ.CZ` leaf, and the ordinary
`lower_seq`/`lower_cif`/`lower_measure`/`lower_H`/`lower_X`/`lower_CX`/`lower_CCX`/`lower_skip`/
`lower_unrollAsc` everywhere else.  `lower_ctrl_of_fresh` is ALSO unusable — the program measures,
so `unitaryFrag (elabProg env) = false`. -/

theorem gidneyFirst_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show ((elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args m)).toBaseCom
    aenv dim lenv off).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CCX, FormalRV.Lang.elab_CX]
  exact lower_seq aenv
    (lower_seq aenv (lower_CCX aenv _ _ _ lenv off) (lower_CX aenv _ _ lenv off))
    (lower_CX aenv _ _ lenv off)

theorem gidneyInterior_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" args m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyInterior_defines
  show ((elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" args m)).toBaseCom
    aenv dim lenv off).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) eenv hfind args hm, hbody,
    show f + 4 = f+1+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CCX, FormalRV.Lang.elab_CX]
  exact lower_seq aenv (lower_seq aenv
      (lower_seq aenv (lower_CCX aenv _ _ _ lenv off) (lower_CX aenv _ _ lenv off))
      (lower_CX aenv _ _ lenv off))
    (lower_CX aenv _ _ lenv off)

/-- ★ The one gadget whose lowering is NAMED rather than merely `isSome`: `gidneyLast` opens with
    an UNCONDITIONAL `CCX`, so its lowering has a `Com.embedU` leaf and `0 < comOps` follows
    WITHOUT using `W`'s `2 ≤ n`.  (The `ite` behind it is the `i = 0` truncation guard and may be
    `skip`; the `CCX` never is.) -/
theorem gidneyLast_elab_lower_ops {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" args m)).toBaseCom aenv dim lenv off
        = some C ∧ 0 < comOps C := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyLast_defines
  show ∃ C : BaseCom dim,
    (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" args m)).toBaseCom aenv dim lenv off
      = some C ∧ 0 < comOps C
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CCX, FormalRV.Lang.elab_ite,
    FormalRV.Lang.elab_CX, FormalRV.Lang.elab_skip]
  refine lower_seq_ops_left (lower_CCX_ops aenv _ _ _ lenv off) ?_
  exact ite_lower (lower_CX aenv _ _ lenv off) (lower_skip aenv lenv off)

theorem gidneyLast_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" args m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨C, hC, _⟩ := gidneyLast_elab_lower_ops (dim := dim) aenv eenv lenv f args m hm off
  rw [hC]
  rfl

theorem finalCxCascade_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (nE : GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show ((elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] m)).toBaseCom
    aenv dim lenv off).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  refine lower_unrollAsc aenv (fun k => ?_) _
  simp only [FormalRV.Lang.elab_CX]
  exact lower_CX aenv _ _ lenv off

/-- **★ THE X-BASIS MEASURED AND-UNCOMPUTE RELEASE LOWERS**, ∀ `r`, `t`, `c`, `s`, ∀ offset,
    ∀ fuel ≥ 8 — the cell shared by all three reverse-pass gadgets.

    ⚠ 2026-08-18 — **THE CELL GAINED A RECORD SLOT AND THIS STATEMENT FOLLOWED IT.**  It used to be
    stated on `measure c c ⨾ cif c …`, i.e. the release measuring the carry INTO ITSELF, because
    `GateLangLower` discarded `Circ.measure`'s second index.  The lowering now honours that index and
    `GidneyPrograms.measANDNRelease r t c s` writes RECORD SLOT `s` (`GidneyPrograms.lean:145`), so
    the circuit this theorem is about is `measure c s ⨾ cif s …` with `s` ABSTRACT and INDEPENDENT of
    `c`.  ⇒ strictly more general than the statement it replaces (the old one is the `s := c`
    instance), and the proof is unchanged: `lower_measure`/`lower_cif` never look at the index.

    ⚠ THIS IS THE `ctrlFree` OBSTRUCTION, DISCHARGED: the fifth rule below is `lower_ctrl_Rz`,
    which fires on `Circ.CZ r t` — the node `ctrlFree` refuses and the lowering always accepts. -/
theorem release_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (r t c s : GExpr) (off : Nat) :
    ((elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))).toBaseCom aenv dim lenv off).isSome = true := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  simp only [FormalRV.Lang.elab_seq, FormalRV.Lang.elab_H, FormalRV.Lang.elab_measure,
    FormalRV.Lang.elab_cif, FormalRV.Lang.elab_X, FormalRV.Lang.elab_ctrl, FormalRV.Lang.elab_Rz]
  exact lower_seq aenv (lower_H aenv _ lenv off)
    (lower_seq aenv (lower_measure aenv _ _ lenv off)
      (lower_cif aenv
        (lower_seq aenv
          (lower_seq aenv (lower_X aenv _ lenv off)
            (lower_seq aenv (lower_ctrl_Rz aenv _ _ _ lenv off) (lower_X aenv _ lenv off)))
          (lower_X aenv _ lenv off))))

theorem gidneyMeasLastRev_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" args m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasLastRev_defines
  show ((elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" args m)).toBaseCom
    aenv dim lenv off).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind args hm, hbody,
    show f + 9 = f+1+1+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq]
  refine lower_seq aenv ?_ (release_elab_lowers aenv eenv lenv f _ _ _ _ off)
  simp only [FormalRV.Lang.elab_ite, FormalRV.Lang.elab_CX, FormalRV.Lang.elab_skip]
  exact ite_lower (lower_CX aenv _ _ lenv off) (lower_skip aenv lenv off)

theorem gidneyMeasInteriorRev_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv)
    (f : Nat) (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" args m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasInteriorRev_defines
  show ((elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" args m)).toBaseCom
    aenv dim lenv off).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind args hm, hbody,
    show f + 11 = f+1+1+1+1+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CX]
  exact lower_seq aenv (lower_CX aenv _ _ lenv off)
    (lower_seq aenv (lower_CX aenv _ _ lenv off)
      (lower_seq aenv (lower_CX aenv _ _ lenv off)
        (release_elab_lowers aenv eenv lenv f _ _ _ _ off)))

theorem gidneyMeasFirstRev_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show ((elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args m)).toBaseCom
    aenv dim lenv off).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+1+1+1+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CX]
  exact lower_seq aenv (lower_CX aenv _ _ lenv off)
    (lower_seq aenv (lower_CX aenv _ _ lenv off)
      (release_elab_lowers aenv eenv lenv f _ _ _ _ off))

theorem gidneyForwardProp_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (mE : GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show ((elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] m)).toBaseCom
    aenv dim lenv off).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  refine lower_unrollAsc aenv (fun k => ?_) _
  simp only [FormalRV.Lang.elab_ite]
  refine ite_lower ?_ ?_
  · refine gidneyInterior_elab_lowers aenv _ lenv f _ _ ?_ off
    rfl
  · refine gidneyFirst_elab_lowers aenv _ lenv (f + 1) _ _ ?_ off
    rfl

/-- The forward pass, WITH its `comOps` witness: the `gidneyLast` cell's unconditional `CCX`. -/
theorem gidneyForward_elab_lower_ops {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (nE : GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] m)).toBaseCom
          aenv dim lenv off = some C ∧ 0 < comOps C := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show ∃ C : BaseCom dim,
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] m)).toBaseCom
        aenv dim lenv off = some C ∧ 0 < comOps C
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+1+1+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_seq]
  refine lower_seq_ops_right ?_ ?_
  · refine gidneyForwardProp_elab_lowers aenv eenv lenv f _ _ ?_ off
    rfl
  · refine gidneyLast_elab_lower_ops aenv eenv lenv (f + 4) _ _ ?_ off
    rfl

theorem gidneyMeasReverse_elab_lowers {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) :
    ((elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] m)).toBaseCom
      aenv dim lenv off).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show ((elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] m)).toBaseCom
    aenv dim lenv off).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_seq,
    FormalRV.Lang.elab_forRange]
  refine lower_seq aenv ?_ (lower_seq aenv ?_ ?_)
  · refine gidneyMeasLastRev_elab_lowers aenv eenv lenv (f + 4) _ _ ?_ off
    rfl
  · refine lower_unrollAsc aenv (fun k => ?_) _
    refine gidneyMeasInteriorRev_elab_lowers aenv _ lenv f _ _ ?_ off
    rfl
  · refine gidneyMeasFirstRev_elab_lowers aenv eenv lenv (f + 2) _ _ ?_ off
    rfl

/-- **★★★★★ THE WHOLE MEASURED ADDER LOWERS, AND DOES AT LEAST ONE OPERATION** — ∀ `dim`, ∀ `env`,
    ∀ offset, ∀ fuel ≥ 19.

    ⚠ `0 < comOps` is not decoration: a lowering that was `cskip`, or a `useq` chain of `cskip`s,
    would satisfy `= some C` and prove nothing (`Norm.lean:78`).  The positive witness is
    `gidneyLast (n−1)`'s UNCONDITIONAL `CCX`, whose lowering is a single `Com.embedU` leaf — so the
    count is positive INDEPENDENTLY of `n`, and this survives even the `n ≤ 1` points `W` excludes.
    `measAdder_W`'s `2 ≤ n` is therefore NOT needed here; it is load-bearing for `S`/`A`/`R`, not
    for this, and saying so is part of the discharge. -/
theorem measAdderProg_elab_lower_ops {dim : Nat} (aenv : ArrEnv) (eenv lenv : VarEnv) (f : Nat)
    (off : Nat) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 19) eenv measAdder).toBaseCom aenv dim lenv off = some C
        ∧ 0 < comOps C := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  rw [measAdder_is_the_call]
  show ∃ C : BaseCom dim,
    (elabAt genv aenv (f + 18 + 1) eenv
      (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
        aenv dim lenv off = some C ∧ 0 < comOps C
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_seq]
  -- the forward pass carries the named `CCX` leaf; the other two only have to lower
  refine lower_seq_ops_left ?_ (lower_seq aenv ?_ ?_)
  · refine gidneyForward_elab_lower_ops aenv eenv lenv (f + 7) _ _ ?_ off
    rfl
  · refine finalCxCascade_elab_lowers aenv eenv lenv (f + 13) _ _ ?_ off
    rfl
  · refine gidneyMeasReverse_elab_lowers aenv eenv lenv f _ _ _ ?_ off
    rfl

/-- **★★★★★ DISCHARGED — `measAdderSpec`'s `hLowers`.**  ∀ `dim`, ∀ `env`, at every `W`-admitted
    point: the elaboration of the measured Gidney adder lowers into the canonical IR, and the
    result does at least one operation.  ★ `hw` is UNUSED, and that is a CLAIM rather than an
    oversight — see `measAdderProg_elab_lower_ops`. -/
theorem measAdder_lowers_holds (dim : Nat) (env : VarEnv) (_hw : measAdder_W dim env) :
    ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C :=
  measAdderProg_elab_lower_ops [] env env 5 0

/-! ## §S5. WHAT THE TWO DISCHARGES ARE, AND WHAT THEY ARE NOT -/

/-- The groundness result AT THE SHIPPED CONSTANT: `elabFuel = 24 = 5 + 19`, so this is a statement
    about the object `measAdder_S`, `measAdder_A`, `measAdder_R_depth`, `measAdder_R_space` and
    `measAdder_R_same_object` are all about, and not about some other fuel. -/
theorem measAdderProg_elab_isGround_at_shipped_fuel (env : VarEnv) :
    FormalRV.Lang.isGround (elabProg env) = true :=
  measAdderProg_elab_isGround [] env 5

/-- ⚠ NEGATIVE CONTROL, AND IT IS ATTRIBUTABLE: `19` is the floor, not slack.  At `n = 3` — the
    smallest width at which the interior loop is non-empty, and therefore the width at which the
    deepest path (`gidneyMeasReverse` → `forRange` → `gidneyMeasInteriorRev` → the release → `cif`
    → the fixup body) exists — fuel `18` leaves the program NOT ground.  A closed `Bool`
    computation, so `rfl`. -/
theorem measAdder_elab_is_not_ground_at_18 :
    FormalRV.Lang.isGround (elabAt genv [] 18 [("n", 3), ("cb", 0)] measAdder) = false := rfl

/-- ★ THE `ctrlFree` OBSTRUCTION AT `measAdder`'s OWN NODE — **now REPAIRED, and this records the
    repair rather than the complaint.**  `Circ.CZ` is the release's phase fixup, and
    `Circ.CZ a b = .ctrl a (.Rz b (.lit 0))`, so it is a controlled PHASE: `Circ.toBaseCom`'s
    dedicated `CRz` arm accepts it unconditionally, and `Norm.lean`'s `ctrlFree` now says so.
    At ABSTRACT `r`, `t`, `dim`, `aenv`, `env`, `off`.

    ⚠ HISTORY.  This theorem previously asserted `ctrlFree (Circ.CZ r t) = false` and was cited as
    the reason `Norm.lean:245` (`toBaseCom_isSome_of_comReady_ctrlFree`) is UNUSABLE on this lane.
    Half of that is still true and half is not, and the difference matters:
      * the GUARD no longer refuses the fixup — that was the defect, and it is fixed;
      * §S4 still goes through `lower_ctrl_Rz`, because `measAdder` MEASURES, so it fails
        `comReady`'s companion `unitaryFrag` for independent reasons.
    ⇒ Do not re-derive the old obstruction from the old citation; it names a repaired guard. -/
theorem ctrlFree_admits_the_release_fixup {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (r t : GExpr) :
    ctrlFree (Circ.CZ r t) = true
      ∧ ((Circ.CZ r t).toBaseCom aenv dim env off).isSome = true :=
  ⟨rfl, rfl⟩

/-- ★ TYPE-LEVEL PIN: this is EXACTLY `measAdderSpec`'s `hLowers` hypothesis, not a lookalike.
    If the record's field type moves, this breaks. -/
theorem hLowers_discharged :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C :=
  measAdder_lowers_holds

/-- ★ TYPE-LEVEL PIN: this is EXACTLY `measAdderSpec`'s `hLoopsLive` hypothesis. -/
theorem hLoopsLive_discharged :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      loopsRun [] env (elabProg env) = true :=
  measAdder_loopsLive_holds

#print axioms measAdderProg_elab_isGround
#print axioms measAdderProg_elab_isGround_at_shipped_fuel
#print axioms measAdderProg_elab_lower_ops
#print axioms measAdder_loopsLive_holds
#print axioms measAdder_lowers_holds
#print axioms hLowers_discharged
#print axioms hLoopsLive_discharged
#print axioms measAdder_elab_is_not_ground_at_18
#print axioms ctrlFree_admits_the_release_fixup

#verify_clean Exercise.Spec.MeasAdder.measAdderProg_elab_isGround
#verify_clean Exercise.Spec.MeasAdder.measAdderProg_elab_isGround_at_shipped_fuel
#verify_clean Exercise.Spec.MeasAdder.measAdderProg_elab_lower_ops
#verify_clean Exercise.Spec.MeasAdder.measAdder_loopsLive_holds
#verify_clean Exercise.Spec.MeasAdder.measAdder_lowers_holds
#verify_clean Exercise.Spec.MeasAdder.hLowers_discharged
#verify_clean Exercise.Spec.MeasAdder.hLoopsLive_discharged
#verify_clean Exercise.Spec.MeasAdder.measAdder_elab_is_not_ground_at_18
#verify_clean Exercise.Spec.MeasAdder.ctrlFree_admits_the_release_fixup
#verify_clean Exercise.Spec.MeasAdder.release_elab_lowers
#verify_clean Exercise.Spec.MeasAdder.gidneyForward_elab_lower_ops
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasReverse_elab_lowers

/-- **★★★★★★ THE RECORD ACCEPTS BOTH, IN ITS OWN SLOTS.**  `measAdderSpec`'s NINE hypotheses, with
    `hLowers` and `hLoopsLive` SUPPLIED and the other seven still open.  (⚠ It was TEN until
    2026-08-16; the tenth, `hNrefuted`, is now DISCHARGED inside `measAdderSpec` itself by
    `measAdder_N_refuted_holds` — see `MeasAdder.lean` §5a–§5c.)  This is the pin that no
    lookalike type can pass: it is the record's own application, positionally. -/
noncomputable def measAdderSpec_structuralSlotsFilled
    (h3 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (h4 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
    (h5 : ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some ce ∧ measAdder_R_count ce)
    (h6 : measAdder_R_depth) (h6b : measAdder_R_space) (h6c : measAdder_R_same_object)
    (h7 : measAdder_N_moves) :
    GadgetSpec :=
  measAdderSpec measAdder_lowers_holds measAdder_loopsLive_holds h3 h4 h5 h6 h6b h6c h7

#print axioms measAdderSpec_structuralSlotsFilled
#verify_clean Exercise.Spec.MeasAdder.measAdderSpec_structuralSlotsFilled

end Exercise.Spec.MeasAdder
