/-  **THE TRANSPORT CHECK — is the emitted `.qec` the compilation of its `.qppm`?**

    Parsing proves a `.qec` is well-formed against its OWN header.  It says nothing about whether it
    is the compilation of the file it came from.  This probe counts the same quantities on BOTH
    sides, from sources that share no code, and requires them to agree:

      SOURCE   a census over `QParamPPMAST` — the `.qppm` IR, before any lowering
      TARGET   the emitted `.qec` TEXT, parsed by `File.parseQecFile`, counted by the canonical
               `Kernel/Resource` and `Kernel/DecodeColumn` columns

    ⚠⚠ THE TWO WALKS SHARE NO CODE.  One counter run twice agrees with itself no matter what the
    compiler did between them — which is the failure mode this exists to exclude, and the reason
    the emitter's own `resource` line (counted off the lowered TERM) is NOT sufficient on its own.

    ★★ THE SOURCE MATCH IS EXHAUSTIVE — SEVENTEEN ARMS, NO CATCH-ALL.  `QParamPPMAST` has 17
    constructors and every one is written out.  A `| _ => {}` would make a census that SILENTLY
    misses whatever is added next, and this repository has paid for that class of defect
    repeatedly; here the compiler is what guarantees completeness.

    ## What must agree, and why each is the right invariant

      MERGES    one Pauli-product measurement with ≥ 2 factors ⇒ exactly ONE lattice-surgery merge.
                ⚠ A ONE-factor `measP` is NOT a merge: `ResourceKernel.canMerge` needs two patches,
                so it lowers to a single-patch destructive READ.  Counting it as a merge would make
                the two sides disagree for a correct compiler.
      EXTRACTS  one `extract` per merge AND per read — the `d_m` rounds of merged syndrome.
      DECODES   one `decode` per `extract` — no syndrome left unprocessed.
      MAGIC     one draw per `prepMagic`.

    ⚠ `allocs` is NOT compared: the `.qppm` has no ancilla-region concept, so any number the QEC
    side reports would be checked against nothing.  Saying so beats inventing a source count.

    ## What is NOT claimed

    This is a COUNT, not an operator identity.  It shows the compiler emits one merge per PPM and
    loses none; it does not show the seam's check product equals the requested Pauli — that is
    `.refactor/PPM_TO_SURGERY.md` §2, and it needs the `LatticeSurgery` modules wired in. -/
import FormalRV.QParamQEC.File
import FormalRV.QParamQEC.Lower
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC FormalRV.QParamPPM FormalRV.QEC.Kernel
open FormalRV.Descent.CoherentPPM

/-- What a census counts. -/
structure PPMTally where
  merges : Nat := 0
  reads  : Nat := 0
  magic  : Nat := 0
  deriving Repr, DecidableEq, Inhabited

instance : Add PPMTally := ⟨fun a b => ⟨a.merges + b.merges, a.reads + b.reads, a.magic + b.magic⟩⟩

/-- Extractions a census implies: one per merge, one per read. -/
def PPMTally.extracts (c : PPMTally) : Nat := c.merges + c.reads

/-- **THE SOURCE CENSUS.**  Loops are UNROLLED at the parameter point, exactly as the QEC columns'
`sumOver` unrolls, so a body whose count depends on the trip index is handled rather than assumed
uniform.  Calls are resolved against the gadget table under a fuel.

⚠ `fuel = 0` returns a census AND a flag; the caller must treat exhaustion as a FAILURE.  A silent
zero here would under-count a call to exactly the amount nobody noticed. -/
partial def srcCensus (genv : List PPMGadget) (env : FormalRV.Shor.Program.GateLang.VarEnv) :
    Nat → QParamPPMAST → PPMTally × Bool
  | 0, _ => ({}, false)
  | _ + 1, .nop => ({}, true)
  | f + 1, .app a b =>
      let (x, ok1) := srcCensus genv env (f + 1) a
      let (y, ok2) := srcCensus genv env (f + 1) b
      (x + y, ok1 && ok2)
  -- ★ THE TWO MEASUREMENT ARMS, and the distinction that matters
  | _ + 1, .measP P _ => (if 2 ≤ P.length then { merges := 1 } else { reads := 1 }, true)
  | _ + 1, .meas _ _ => ({ reads := 1 }, true)
  | _ + 1, .prepMagic _ _ => ({ magic := 1 }, true)
  -- ★ loops: UNROLLED at this point
  | f + 1, .forRange v lo hi b =>
      let l := lo.eval env; let h := hi.eval env
      (List.range (h - l)).foldl
        (fun (acc : PPMTally × Bool) k =>
          let (c, ok) := srcCensus genv (((v, l + k) :: env)) (f + 1) b
          (acc.1 + c, acc.2 && ok)) ({}, true)
  | f + 1, .forRangeH v lo hi b =>
      let l := lo.eval env; let h := hi.eval env
      (List.range (h - l)).foldl
        (fun (acc : PPMTally × Bool) k =>
          let (c, ok) := srcCensus genv (((v, l + k) :: env)) (f + 1) b
          (acc.1 + c, acc.2 && ok)) ({}, true)
  | f + 1, .forRangeDown v hi b =>
      let h := hi.eval env
      (List.range h).foldl
        (fun (acc : PPMTally × Bool) k =>
          let (c, ok) := srcCensus genv (((v, h - 1 - k) :: env)) (f + 1) b
          (acc.1 + c, acc.2 && ok)) ({}, true)
  -- ★ a guard picks EXACTLY ONE branch, which is what `iteProg` compiles to
  | f + 1, .ite p thn els =>
      if p.eval env then srcCensus genv env (f + 1) thn else srcCensus genv env (f + 1) els
  | f + 1, .cond _ b => srcCensus genv env (f + 1) b
  | f + 1, .embed _ b => srcCensus genv env (f + 1) b
  | f + 1, .call nm args _ =>
      match genv.find? (fun g => g.name == nm) with
      | none => ({}, false)          -- an undeclared callee is a FAILURE, not a zero
      | some g =>
          let e' := (g.params.zip args).foldl (fun e (p, a) => (p, a.eval env) :: e) []
          srcCensus genv e' f g.body
  -- ★ THE ARMS THAT MEASURE NOTHING — written out, not swallowed by a catch-all
  | _ + 1, .gate _ => ({}, true)
  | _ + 1, .rot _ => ({}, true)
  | _ + 1, .frameP _ => ({}, true)
  | _ + 1, .frameC _ => ({}, true)
  | _ + 1, .ppmRot _ _ _ _ _ _ _ => ({}, true)

/-- source path, output name, parameter point — mirrors the emitter's job list. -/
def jobs : List (String × String × List (String × Nat)) :=
  [ ("FormalRV/PPM/Examples/10_DJ.qppm",        "10_DJ",        [("n", 4), ("a", 5), ("rec", 1)])
  , ("FormalRV/PPM/Examples/20_Grover.qppm",    "20_Grover",    [("n", 4), ("k", 2), ("s", 1), ("anc", 1), ("rec", 1)])
  , ("FormalRV/PPM/Examples/30_MeasAdder.qppm", "30_MeasAdder", [("n", 2)])
  , ("FormalRV/PPM/Examples/ex_DJ.qppm",        "ex_DJ",        [("n", 4), ("a", 5), ("rec", 1)])
  , ("FormalRV/PPM/Examples/ex_MeasAdder.qppm", "ex_MeasAdder", [("n", 2)]) ]

def main : IO Unit := do
  let mut agree := 0
  let mut total := 0
  for (src, nm, pt) in jobs do
    total := total + 1
    -- ⚠ TWO ENVIRONMENTS, deliberately: `GExpr.eval` takes an ASSOCIATION LIST and the QEC
    --   columns take a FUNCTION.  They are built from the SAME point, so they cannot disagree.
    let envL : FormalRV.Shor.Program.GateLang.VarEnv := pt
    let env : String → Nat := fun v => ((pt.find? (fun p => p.1 == v)).map Prod.snd).getD 0
    let txt ← FormalRV.QParamSpec.Core.SourceLoad.loadProg src
    let qec ← FormalRV.QParamSpec.Core.SourceLoad.loadProg s!"FormalRV/QEC/Exercises/{nm}.qec"
    match Parser.parseFile txt, File.parseQecFile qec with
    | .error e, _ => IO.println s!"{nm}: .qppm PARSE FAILED: {e.take 80}"
    | _, .error e => IO.println s!"{nm}: .qec REFUSED: {e.take 90}"
    | .ok f, .ok q =>
      let res : PPMTally × Bool := srcCensus f.gadgets envL (f.gadgets.length + 2) f.prog
      let S : PPMTally := res.1
      let ok : Bool := res.2
      if !ok then IO.println s!"{nm}: SOURCE CENSUS INCOMPLETE (fuel or undeclared callee)" else
      -- ★ the TARGET side: resolve the parsed file's calls, then use the CANONICAL columns.
      match File.resolveProg q.gadgets q.prog with
      | .error e => IO.println s!"{nm}: .qec will not resolve: {e.take 80}"
      | .ok rp =>
        let tm := Resource.progMerges env rp
        let te := Decode.progExtracts env rp
        let td := Decode.progDecodes env rp
        let tg := Resource.progMagic env rp
        let okM := S.merges == tm
        let okE := S.extracts == te
        let okD := te == td
        let okG := S.magic == tg
        if okM && okE && okD && okG then
          agree := agree + 1
          IO.println s!"{nm}: ✔ merges {tm} = {S.merges} | extracts {te} = {S.extracts} | \
decodes {td} | magic {tg} = {S.magic}"
        else
          IO.println s!"{nm}: ✗ merges src={S.merges} qec={tm} | extracts src={S.extracts} \
qec={te} | decodes={td} | magic src={S.magic} qec={tg}"
  IO.println ""
  IO.println s!"--- {agree}/{total} agree with their `.qppm` ---"
