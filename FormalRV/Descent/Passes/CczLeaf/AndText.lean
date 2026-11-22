import FormalRV.Descent.Passes.CczLeaf.CcxText
import FormalRV.QParamSpecPPM.Surface.FromQppm

/-!
# The S-AND template at one parameter point: its text

`andTelAt` is the text of rule S-AND (OCaml `Ppmc.and_tel`, docs/design/CCZ_SELECTION_PASS.md
§8.17): the Toffoli of a machine without mixed products.  Twelve sites (the `|CCZ>` state
`s, s+1, s+2`, three `|Y+>` at `s+3, s+4, s+5`, three per fix-up) and twenty-four records.

`andFixture` is the parse of the `.qppm` file the OCaml compiler prints for the source
`program one[q: 3, c: 0]: CCX(0, 1, 2)` under `prepare_mapped_qppm --and-open`; the file's text is
the string of the `qppm_text_def` below.  `and_text_fixture`: that program and `andTelAt 0 0 0 1 2`
(site and record expressions evaluated) have the same statements, an equality the kernel
decides.  The trust boundary of the parse is that of `qppm_def`: the `.qppm` reader and the
`ToExpr` reflection.

The template's channel is `CczTeleport.and_channel` (FormalRV/QParamPPM/CczTeleport/And): the
command `andCom` there is this text statement by statement, with the two fix-up blocks abstract.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM

/-- The S-AND template (`Ppmc.and_tel`) at site `s` and record base `mb`: controls `a`, `b`,
target `t`. -/
def andTelAt (s mb a b t : GExpr) : QParamPPMAST :=
  let site := fun i : Nat => GExpr.add s (.lit i)
  let on := fun (i : Nat) (body : QParamPPMAST) => QParamPPMAST.cond (mAt mb i) body
  let fa : PFactorS := ⟨a, .z, .q⟩
  let fb : PFactorS := ⟨b, .z, .q⟩
  let ft : PFactorS := ⟨t, .z, .q⟩
  let xt : PFactorS := ⟨t, .x, .q⟩
  let kFrames := fun (under : List Nat) (f : PFactorS) =>
    under.foldr on (.frameP [f]) ::
      [0, 1, 2, 9, 11].map (fun i => under.foldr on (on i (.frameP [f])))
  QParamPPMAST.seqAll
    ([ .prepMagic .cczState s
     , .prepMagic .yState (site 3), .prepMagic .yState (site 4), .prepMagic .yState (site 5)
     , .measP [⟨site 3, .z, .anc⟩, ⟨site 4, .z, .anc⟩, ⟨site 5, .z, .anc⟩] (mAt mb 0)
     , .measP [⟨site 5, .x, .anc⟩] (mAt mb 1)
     , .measP [⟨site 2, .z, .anc⟩, ⟨site 3, .z, .anc⟩] (mAt mb 2)
     , .measP [⟨site 2, .x, .anc⟩] (mAt mb 3)
     , .measP [⟨site 3, .x, .anc⟩] (mAt mb 4)
     , .measP [fa, ⟨site 0, .z, .anc⟩] (mAt mb 5)
     , .measP [fb, ⟨site 1, .z, .anc⟩] (mAt mb 6)
     , .measP [⟨site 0, .x, .anc⟩] (mAt mb 7)
     , .measP [⟨site 1, .x, .anc⟩] (mAt mb 8)
     , .measP [xt] (mAt mb 9)
     , .measP [ft, ⟨site 4, .z, .anc⟩] (mAt mb 10)
     , .measP [⟨site 4, .x, .anc⟩] (mAt mb 11)
     , on 5 (cnotQuartersAt (site 6) (.add mb (.lit 12)) b t)
     , on 6 (cnotQuartersAt (site 9) (.add mb (.lit 18)) a t)
     , .frameP [xt] ] ++
     [0, 1, 3, 4, 10].map (fun i => on i (.frameP [xt])) ++ [on 5 (on 6 (.frameP [xt]))] ++
     kFrames [] ft ++ [on 7 (.frameP [fa])] ++ kFrames [6] fa ++
     [on 8 (.frameP [fb])] ++ kFrames [5] fb)

/-! ## The text the OCaml compiler prints -/

/-- `qppm_text_def name := "text"` declares `name : QParamPPMAST` as the parse of the program of
the `.qppm` text, as `qppm_def` does for a file. -/
syntax (name := qppmTextDef) "qppm_text_def " ident " := " str : command

open Lean Lean.Elab Lean.Elab.Command in
@[command_elab qppmTextDef]
def elabQppmTextDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_text_def $nm:ident := $txt:str) => do
      match FormalRV.QParamPPM.Parser.parseFile txt.getString with
      | .error e => throwError s!"qppm_text_def: REFUSED — {e}"
      | .ok f =>
          let val := toExpr f.prog
          liftTermElabM do
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``QParamPPMAST
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

/-! `andFixture`: the program of the `.qppm` file that `prepare_mapped_qppm --and-open` prints for
the source `program one[q: 3, c: 0]: CCX(0, 1, 2)`; the string is that file. -/

qppm_text_def andFixture := "noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
        prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
        idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
        frame                      : Φ~ = Φ
        N_L = 33
        N_T = 1
        N_I = V

program[q: 3, c: 3]:
  prepare |CCZ> -> anc[0]
  prepare |Y+> -> anc[3]
  prepare |Y+> -> anc[4]
  prepare |Y+> -> anc[5]
  measure Z anc[3] Z anc[4] Z anc[5] -> m[0]
  measure X anc[5] -> m[1]
  measure Z anc[2] Z anc[3] -> m[2]
  measure X anc[2] -> m[3]
  measure X anc[3] -> m[4]
  measure Z q[0] Z anc[0] -> m[5]
  measure Z q[1] Z anc[1] -> m[6]
  measure X anc[0] -> m[7]
  measure X anc[1] -> m[8]
  measure X q[2] -> m[9]
  measure Z q[2] Z anc[4] -> m[10]
  measure X anc[4] -> m[11]
  when m[5]:
    prepare |Y+> -> anc[6]
    measure Z q[1] X q[2] Z anc[6] -> m[12]
    measure X anc[6] -> m[13]
    when m[12]:
      frame Z q[1] X q[2]
    when m[13]:
      frame Z q[1] X q[2]
    prepare |Y+> -> anc[7]
    measure Z q[1] Z anc[7] -> m[14]
    measure X anc[7] -> m[15]
    when m[14]:
      frame Z q[1]
    when m[15]:
      frame Z q[1]
    frame Z q[1]
    prepare |Y+> -> anc[8]
    measure X q[2] Z anc[8] -> m[16]
    measure X anc[8] -> m[17]
    when m[16]:
      frame X q[2]
    when m[17]:
      frame X q[2]
    frame X q[2]
  when m[6]:
    prepare |Y+> -> anc[9]
    measure Z q[0] X q[2] Z anc[9] -> m[18]
    measure X anc[9] -> m[19]
    when m[18]:
      frame Z q[0] X q[2]
    when m[19]:
      frame Z q[0] X q[2]
    prepare |Y+> -> anc[10]
    measure Z q[0] Z anc[10] -> m[20]
    measure X anc[10] -> m[21]
    when m[20]:
      frame Z q[0]
    when m[21]:
      frame Z q[0]
    frame Z q[0]
    prepare |Y+> -> anc[11]
    measure X q[2] Z anc[11] -> m[22]
    measure X anc[11] -> m[23]
    when m[22]:
      frame X q[2]
    when m[23]:
      frame X q[2]
    frame X q[2]
  frame X q[2]
  when m[0]:
    frame X q[2]
  when m[1]:
    frame X q[2]
  when m[3]:
    frame X q[2]
  when m[4]:
    frame X q[2]
  when m[10]:
    frame X q[2]
  when m[5]:
    when m[6]:
      frame X q[2]
  frame Z q[2]
  when m[0]:
    frame Z q[2]
  when m[1]:
    frame Z q[2]
  when m[2]:
    frame Z q[2]
  when m[9]:
    frame Z q[2]
  when m[11]:
    frame Z q[2]
  when m[7]:
    frame Z q[0]
  when m[6]:
    frame Z q[0]
  when m[6]:
    when m[0]:
      frame Z q[0]
  when m[6]:
    when m[1]:
      frame Z q[0]
  when m[6]:
    when m[2]:
      frame Z q[0]
  when m[6]:
    when m[9]:
      frame Z q[0]
  when m[6]:
    when m[11]:
      frame Z q[0]
  when m[8]:
    frame Z q[1]
  when m[5]:
    frame Z q[1]
  when m[5]:
    when m[0]:
      frame Z q[1]
  when m[5]:
    when m[1]:
      frame Z q[1]
  when m[5]:
    when m[2]:
      frame Z q[1]
  when m[5]:
    when m[9]:
      frame Z q[1]
  when m[5]:
    when m[11]:
      frame Z q[1]

spec program:
  ensures    unspecified  within ||Tr_anc(.)||_1 <= 2 * (pL * N_L + pT * N_T + pI * N_I)
  resource   { meas: 24, frame: 43, magicT: 1, synthEps: 0, bound: upper }
"

/-- Every closed expression as its value. -/
def groundE (e : GExpr) : GExpr := .lit (e.eval [] [])

/-- The statements of a body in order: sequences opened, and the body of a `when` again a
sequence of statements.  Two bodies with the same statements are the same text. -/
def stmtsOf : QParamPPMAST → List QParamPPMAST
  | .app a b => stmtsOf a ++ stmtsOf b
  | .cond c body => [.cond c (QParamPPMAST.seqAll (stmtsOf body))]
  | x => [x]

/-- **The template is the text the OCaml compiler prints**, statement by statement: the program
of the printed file and `andTelAt` at site 0, record base 0 and operands 0, 1, 2 (expressions
evaluated) have the same statements. -/
theorem and_text_fixture :
    stmtsOf ((andTelAt (.lit 0) (.lit 0) (.lit 0) (.lit 1) (.lit 2)).mapExprs groundE) =
      stmtsOf andFixture := by
  decide

/-- The fixture has the template's 45 statements at the top level. -/
theorem and_text_count : (stmtsOf andFixture).length = 45 := by decide

#verify_clean and_text_fixture

end FormalRV.Descent.Passes
