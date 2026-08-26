/-
  scripts/EmitQecFromQppm
  ───────────────────────
  **THE COMPILER: `.qppm` → `.qec` TEXT.  ALL FOURTEEN ARTIFACTS.**

  ⚠ This is a COMPILER, not a printer for a hand-built Lean term.  The distinction is the owner's
  rule — *"you should directly write .qec file, and only parse it by Lean; .qec file is the first
  class citizen"* — and it is respected here: the SOURCE is a `.qppm`, the OUTPUT is `.qec` text,
  and no `.qec` is ever a print of a Lean program someone typed.

  ★ The emitted text is the artifact.  `qec_def` then binds it, and the obligation is that parse.

  ## ★★ THE JOB LIST IS ALL FOURTEEN, AND A REFUSAL IS AN OUTCOME

  It used to be FIVE — the five that happened to lower.  The nine others were not listed, so the
  compiler could not fail on them and its output looked complete.  A job list that contains only
  the jobs that work is a report about itself.  Every `.qppm` in the corpus is listed here; each
  one lands in exactly one of:

    PROGRAM   a `program` block, lowered, written
    LIBRARY   no `program` block — its GADGETS are written, as `gadget nm(formals):` blocks
    REFUSED   the lowering said no, and the reason is printed in full

  ⚠ WHAT IS NOT PARAMETRIC HERE, AND WHY.  `BlockFamily.count : Nat` — a code-block COUNT is a
  numeral in the declaration type, so the `codes:` line is emitted at a chosen parameter point even
  though the PROGRAM stays parametric.  Making it symbolic means `count : IdxExpr`, which changes a
  structure with many consumers; recorded rather than silently papered over.

  ⚠ The naive sequential qubit map (owner's rule) is why ONE family of `k = 1` patches is emitted:
  the inverse of `flatIdx` is then the identity, so `q[i]` is `Q[i][0]` with no arithmetic — and
  `IdxExpr` has no division to express the general inverse with.
-/
import FormalRV.QParamQEC.Lower
import FormalRV.QParamQEC.Render
import FormalRV.QParamQEC.AncBand
import FormalRV.QParamQEC.SurfaceFill
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC FormalRV.QParamPPM FormalRV.QEC FormalRV.QEC.Kernel

/-- **★★ THE CODE DISTANCE IS PER JOB, AND FOR THE TWO AUDITED PAPERS IT IS THE PAPER'S OWN.**

`d` used to be the literal `3` at five sites in this file (`LowerCtx.ofDistance 3`,
`rotatedSurface 3` twice, and the `"3"` printed into two `codes:` lines).  That is the right default
for the teaching corpus — `01_primer` … `ex_MeasAdder` are read by hand — and the WRONG one for the
two paper artifacts, whose whole point is to be the resource statement the paper makes:

  · `60_GE2021` — **d = 27**, the rotated surface patch `[[729,1,27]]`.
    `Audit/GidneyEkera2021/Infra/PhysicalSyndrome.lean:145` (`ge2021Distance := 27`) and
    `Infra/L4_Code.lean:26` (`n := 1568 = 2(d+1)²` with spacing, `d := 27`).
  · `70_Gidney2025` — **d = 25**, the HOT patch `[[625,1,25]]`.
    `Audit/Gidney2025/L4_Code.lean:29` (`{ n := 1352, k := 1, d := 25 }`, `1352 = 2·26²`) and
    `Codegen.lean:51` ("a HOT distance d=25 surface code").

⚠ THE `[[n,k,d]]` IN THE EMITTED `codes:` LINE IS THE **CODE**, NOT THE FOOTPRINT.  The papers quote
`2(d+1)²` — 1568 and 1352 — which is a patch's physical FOOTPRINT including its syndrome ancillas and
inter-patch spacing.  `CSSCode.n` is the DATA qubit count of the rotated patch, `d²`: 729 and 625.
Writing the paper's footprint into `[[n,…]]` would be refused by `parseCodeType`, and rightly — it
would claim `rotatedSurface 27` has 1568 data qubits.  The two numbers are both true and they are
about different things.

⚠ CHANGING `d` IS NOT COSMETIC — it moves five derived columns at once: `rounds=d` on every extract
and decode, the syndrome band `rounds × Σ checkCount` (`checkCount = d² - 1` per patch), the merge
ancilla `chainAncTiles d k = k·d - 1`, and the merged block's `Σ n`.  Which is why it is ONE field
here rather than a constant repeated per site. -/
def jobs : List (String × String × Nat × List (String × Nat)) :=
  [ ("FormalRV/PPM/Examples/01_primer.qppm",    "01_primer",    3, [("n", 2)])
  , ("FormalRV/PPM/Examples/10_DJ.qppm",        "10_DJ",        3, [("n", 4), ("a", 5), ("rec", 1)])
  , ("FormalRV/PPM/Examples/20_Grover.qppm",    "20_Grover",    3, [("n", 4), ("k", 2), ("s", 1), ("anc", 1), ("rec", 1)])
  , ("FormalRV/PPM/Examples/30_MeasAdder.qppm", "30_MeasAdder", 3, [("n", 2)])
  , ("FormalRV/PPM/Examples/ex_DJ.qppm",        "ex_DJ",        3, [("n", 4), ("a", 5), ("rec", 1)])
  , ("FormalRV/PPM/Examples/ex_Grover.qppm",    "ex_Grover",    3, [("n", 4), ("k", 2), ("s", 1), ("anc", 1), ("rec", 1)])
  , ("FormalRV/PPM/Examples/ex_Lookup.qppm",    "ex_Lookup",    3, [("n", 4), ("d", 2)])
  , ("FormalRV/PPM/Examples/ex_MeasAdder.qppm", "ex_MeasAdder", 3, [("n", 2)])
  , ("FormalRV/PPM/Examples/cuccaro.qppm",      "cuccaro",      3, [("n", 3)])
  , ("FormalRV/PPM/Examples/gidney.qppm",       "gidney",       3, [("n", 3)])
  , ("FormalRV/PPM/Examples/modmult.qppm",      "modmult",      3, [("n", 3)])
  , ("FormalRV/PPM/Examples/40_Lookup.qppm",    "40_Lookup",    3, [("n", 4), ("d", 2)])
  , ("FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm",  "60_GE2021",     27, [("n", 4)])
  , ("FormalRV/Audit/Gidney2025/70_Gidney2025.qppm",   "70_Gidney2025", 25, [("n", 4)]) ]

/-- **THE LOWERING CONTEXT — WITHOUT ROUTING.**

**Owner, 2026-08-24:** *"There is no need to consider routing at QEC layer, please delete all
`request route[1,0,3)` and `release`.  They are illegal."*

`LowerCtx.emitCorridor` already existed for exactly this, defaulting TRUE, and `Lower.lean` §E
records why: `ResourceKernel.canMerge` demands `s.grant.isSome`, so a corridor-free program is one
`Kern.step` REFUSES at the merge.  That consequence is unchanged and is not hidden — it is now the
consequence of a ruling rather than of a default nobody chose.  ★ The flag existing is why this is
a one-line change and not a rewrite: the decision was always meant to be somebody's. -/
def corridorFree (d : Nat) : LowerCtx := { LowerCtx.ofDistance d with emitCorridor := false }

/-- **THE LOWERING CONTEXT WITH A REAL ANCILLA PATCH.**

⚠⚠ `LowerCtx.ofDistance` sets `ancBand := ⟨"A", .var "ancPatch0", 1⟩` — a FREE IDENTIFIER.  Every
merge therefore named `Q[ancPatch0][0]`, which grounds to patch **0**, colliding with the first data
patch; `obMergedN` then saw ONE distinct operand where two were declared and reported *"declared
n = 18 but its operands hold 9"*.  That single defect is what kept every emitted artifact from
parsing, and it was an ancilla-INDEXING bug wearing an arithmetic contradiction's clothes.

★ The ancilla patch sits JUST PAST THE DATA — patch `width` in the one register the emitter lays
out — so it is distinct from every data patch by construction.
★ MEASURED: the whole corpus uses exactly ONE ancilla slot (`ancPatch0` and `ancPatch0 + 0` are the
only offsets that appear), which is `Lower.lean` §H's *"an implicitly-recycled single slot"*.  So
one extra patch is enough, and `q:` grows by exactly one. -/
def ctxFor (d width : Nat) : LowerCtx :=
  { corridorFree d with ancBand := ⟨"Q", .lit width, 1⟩ }

/-- **★★ THE COMPILER READS BACK WHAT IT JUST WROTE.**

⚠⚠ "It was written" is not "it is an artifact".  Nine `.qec` files were being produced, counted and
reported as compiled while the READER refused every one of them — text shaped like the language
rather than text IN it.  A compiler that cannot read back its own output has not compiled anything,
and the only way that fact travels is to print it on the SAME line as the write. -/
def verdictOf (out : String) : String :=
  match FormalRV.QParamQEC.File.parseQecFile out with
  | .ok _    => "✔ parses"
  | .error e => s!"✗ NOT IN THE LANGUAGE — {e.take 88}"

/-- **★ A RUN WITH ARGUMENTS EMITS ONLY THE JOBS IT NAMES.**

⚠ This is not a convenience.  `FormalRV/QEC/Exercises/` is written by several sessions, and a
compiler whose only mode is "regenerate all fourteen" cannot be used to add one artifact without
overwriting the other thirteen from whatever the current lowering happens to produce.  With no
arguments the behaviour is exactly what it was: the whole job list. -/
def main (args : List String) : IO Unit := do
  let sel := args.filter (fun a => !a.startsWith "-")
  let all := jobs
  let jobs := if sel.isEmpty then all else all.filter (fun j => sel.contains j.2.1)
  if jobs.isEmpty then
    IO.println s!"no job matches {sel} — known: {(all.map (fun j => j.2.1))}"
    return
  let mut prog := 0
  let mut lib := 0
  let mut refused := 0
  let mut okp := 0
  for (src, nm, dist, pt) in jobs do
    let txt ← FormalRV.QParamSpec.Core.SourceLoad.loadProg src
    match Parser.parseFile txt with
    | .error e => IO.println s!"{nm}: PARSE FAILED: {e.take 120}"; refused := refused + 1
    | .ok f =>
      match ofGExpr f.qubits, ofGExpr f.cwidth with
      | .error e, _ => IO.println s!"{nm}: q-width REFUSED: {e.take 120}"; refused := refused + 1
      | _, .error e => IO.println s!"{nm}: c-width REFUSED: {e.take 120}"; refused := refused + 1
      | .ok qE, .ok cE =>
        let env : String → Nat := fun v => ((pt.find? (fun p => p.1 == v)).map Prod.snd).getD 0
        -- ★ A library declares no program, so its qubit width is whatever its gadgets address.
        --   `max 1` keeps the `codes:` line from declaring ZERO patches, which the reader refuses.
        let width := Nat.max (qE.eval env) 1
        -- ★ width data patches + ONE ancilla patch, at index `width`.
        let fam : BlockFamily := ⟨"Q", width + 1, Codes.Surface.rotatedSurface dist, 1⟩
        let base : File.QecFile :=
          -- ⚠ ONLY THE PARAMETERS THE WITNESS BINDS.  A `.qppm` declares rotation parameters
          --   (`theta`, `phaseNum`, `phaseDen`) that this lowering never reaches — every rotation
          --   is REFUSED — so the point has no value for them, and the reader rightly refuses a
          --   `params` line naming something no `witness` binds ("an unbound parameter reads 0").
          --   Filtering is honest here precisely BECAUSE the program cannot mention them; adding a
          --   value would be inventing one.
          { params := f.params.filter (fun v => pt.any (fun b => b.1 == v)),
            points := [pt], decl := ⟨[fam]⟩
          , qubits := AncBand.addN qE (.lit 1), cbits := cE, anc := .lit 0, prog := .skip, claims := [] }
        if f.prog matches .nop then
          -- ── LIBRARY ────────────────────────────────────────────────────────────────────────
          match lowerEnvOf (ctxFor dist width) f.gadgets with
          | .error e => IO.println s!"{nm}: LIBRARY, gadgets REFUSED: {e.take 120}"
                        refused := refused + 1
          | .ok lg =>
            let qreg : File.RegDecl := ⟨"Surface", .lit (width + 1), "Q"⟩
            let gs0 : List File.Gadget :=
              lg.map (fun e => { name := e.1, formals := e.2.1, body := e.2.2.1, regs := [qreg] })
            -- ★ A library's ancilla is per-GADGET: each body is rebased against its own `abase`
            --   formal, so the CALLER supplies the address.  There is no program to accumulate in.
            let (_, gsA) := AncBand.rebaseGadgets gs0
            let D : QecDecl := ⟨[fam]⟩
            let gs1 := gsA.map (fun g => { g with body := SurfaceFill.addRegArg (.lit 0) (SurfaceFill.prune (SurfaceFill.fill D [] {} g.body).1) })
            let gs := gs1.map (fun g => (g.name, g.formals, g.body, g.regs))
            let mts := (gs1.flatMap (fun g => SurfaceFill.mergedTypes D g.body)).foldl
                         (fun acc t => if acc.any (fun u => u.1 == t.1) then acc else acc ++ [t]) []
            -- ★★ THE GROUP IS DERIVED, NOT PASTED.  `declOfCode` computes the logical basis from
            --   the construction; `declMatchesCode` in the reader then checks the printed block
            --   back against that same construction, so a wrong derivation cannot ship quietly.
            --   ⚠ MERGED types get `none` — nothing constructs them (`PPM_TO_SURGERY.md` §2) and
            --   they never back a register, so the enforcement does not reach them.
            let tys : List File.CodeType :=
              ⟨"Surface", dist * dist, 1, toString dist,
               File.declOfCode (Codes.Surface.rotatedSurface dist),
               some (Codes.Surface.rotatedSurface dist)⟩
                :: mts.map (fun t => ⟨t.1, t.2.1, t.2.2, toString dist, none, none⟩)
            let out := renderLibrary { base with types := tys } gs
            IO.FS.writeFile s!"FormalRV/QEC/Exercises/{nm}.qec" out
            let ns := gs.foldl (fun a g => a + QECProg.nodes g.2.2.1) 0
            IO.println s!"{nm}: LIBRARY  {gs.length} gadget blocks, nodes={ns}  {verdictOf out}"
            lib := lib + 1
            if (File.parseQecFile out).toOption.isSome then okp := okp + 1
        else
          -- ★★★ THE GADGET TABLE IS LOWERED SEPARATELY AND CARRIED, NOT SPLICED.
          --   `lowerBody` no longer inlines, so the program holds `.call` nodes and the file must
          --   DECLARE what they name.  Emitting only the program would produce calls to gadgets
          --   the file does not define — which the reader now refuses, correctly.
          -- ⚠ `lowerBody` builds its OWN `LowerCtx.ofDistance` internally, so it never saw the flag —
          --   the gadgets came out corridor-free and the PROGRAM body did not.  `lowerWith` takes
          --   the context explicitly, which is the whole reason it exists beside `lowerBody`.
          match lowerEnvOf (ctxFor dist width) f.gadgets,
                (lowerWith (ctxFor dist width) f.gadgets f.prog).map Prod.fst with
          | .error e, _ => IO.println s!"{nm}: REFUSED: {e.take 200}"; refused := refused + 1
          | _, .error e => IO.println s!"{nm}: REFUSED: {e.take 200}"; refused := refused + 1
          | .ok lg, .ok p =>
            -- ★★ §0b.  EVERY GADGET DECLARES THE REGISTER ITS BODY ADDRESSES.  The lowering
            --    emits `Q[...]` throughout and `Q` is the program's register; a gadget that
            --    named it without declaring it is exactly the violation the grammar refuses,
            --    and it was sitting in the compiler's own output.
            let qreg : File.RegDecl := ⟨"Surface", .lit (width + 1), "Q"⟩
            let gs0 : List File.Gadget :=
              lg.map (fun e => { name := e.1, formals := e.2.1, body := e.2.2.1, regs := [qreg] })
            -- ★★ THE ANCILLA ALLOCATOR.  Placeholder floorplan rows become 1-D `anc[lo,hi)` bands,
            --    gadgets gain their `abase` formal and every call site gains the matching
            --    argument, and `ancE` is what the `anc:` header must declare — computed by the
            --    SAME walk that hands out the addresses, so the header cannot drift from the body.
            let (gs1, p1, ancE) := AncBand.rebaseFile gs0 p
            -- ★★ §1b.  FILL THE SURFACE FIELDS, after `AncBand` so the ancilla bands are known:
            --    the merge's `with anc[…)` is the enclosing alloc, the extract's `T0[0][0]` is the
            --    open seam, and the syndrome band is ASSIGNED by the same `rounds × checkCount`
            --    product `File.obExtract` checks.
            let D : QecDecl := ⟨[fam]⟩
            -- ★ gadgets FIRST, in declaration order, so the program's walk can price every call.
            let (cApp, gsF) := SurfaceFill.fillGadgets D gs1
            -- ★ NORMALISE LAST.  Indices arriving from `ofGExpr` and from `LowerCtx.rotAnc`'s raw
            --   `.sub` were never folded, so the text carried `k + 1 + 2` and `- 0`.
            let gs := gsF.map (fun g =>
              { g with body := AncBand.normProg
                         (SurfaceFill.addRegArg (.lit 0) (SurfaceFill.prune g.body)) })
            -- ★★ `c:` IS THE SYNDROME WIDTH, NOT THE `.qppm`'s `c:`.  They are DIFFERENT REGISTERS:
            --    the `.qppm`'s `c` is the PPM OUTCOME register (one bit per measurement), while a
            --    `.qec`'s `c` is the SYNDROME band an `extract` writes — `rounds × checkCount` per
            --    extraction.  Carrying the `.qppm` width over gave `c: 9` against a body writing
            --    432 bits.  ★ The total comes from the SAME walk that handed out the bands, so the
            --    header cannot drift from the body.
            let (pFilled, stEnd) := SurfaceFill.fill D cApp {} p1
            -- ★ `fill` already appended each call's `cbase`; only the register base is left.
            let p := AncBand.normProg (SurfaceFill.addRegArg (.lit 0) (SurfaceFill.prune pFilled))
            let cE := stEnd.cbase
            -- ★ and DECLARE every merged type the file binds — a merge names a type `codes:` lists.
            let mts := (gs.flatMap (fun g => SurfaceFill.mergedTypes D g.body)
                          ++ SurfaceFill.mergedTypes D p).foldl
                         (fun acc t => if acc.any (fun u => u.1 == t.1) then acc else acc ++ [t]) []
            -- ★★ THE GROUP IS DERIVED, NOT PASTED.  `declOfCode` computes the logical basis from
            --   the construction; `declMatchesCode` in the reader then checks the printed block
            --   back against that same construction, so a wrong derivation cannot ship quietly.
            --   ⚠ MERGED types get `none` — nothing constructs them (`PPM_TO_SURGERY.md` §2) and
            --   they never back a register, so the enforcement does not reach them.
            let tys : List File.CodeType :=
              ⟨"Surface", dist * dist, 1, toString dist,
               File.declOfCode (Codes.Surface.rotatedSurface dist),
               some (Codes.Surface.rotatedSurface dist)⟩
                :: mts.map (fun t => ⟨t.1, t.2.1, t.2.2, toString dist, none, none⟩)
            let qregs : List File.RegDecl := [⟨"Surface", FormalRV.QEC.Parametric.IdxExpr.lit (width + 1), "Q"⟩]
            -- ★★★ THE `resource` LINE — WITHOUT IT THE COST OBLIGATION PASSES VACUOUSLY.
            --   `claims := []` meant `File.checkClaims` had nothing to compare, so every emitted
            --   artifact satisfied its resource obligation by claiming NOTHING.  That is the exact
            --   shape `01`–`09` demonstrate and `resourceKeysPresent` exists to make visible.
            --
            --   ⚠ WHAT THIS DOES AND DOES NOT PROVE.  The claim is counted off the LOWERED term;
            --   the reader re-counts off the RE-PARSED TEXT.  So agreement proves that RENDERING
            --   AND READING PRESERVE THE PROGRAM — a round trip that broke four separate ways
            --   today (block structure, register double-passing, gadget arity, syndrome bases).
            --   It does NOT independently re-derive the cost from the `.qppm`; the columns are the
            --   same ones on both sides, and saying so is the difference between a check and a
            --   number that agrees with itself.
            let env0 : String → Nat := env
            -- ⚠⚠ NO SILENT FALLBACK.  This was `| .error _ => p`, and resolution WAS failing —
            --   so the claim was counted off a program whose calls cost ZERO (27 merges where the
            --   reader counted 33).  A fallback that substitutes a cheaper object is worse than a
            --   crash: it produces a plausible number.
            -- ★ The gadget formals must include the REGISTER bases, because that is what the
            --   reader synthesises from `Type[N] R` and what `addRegArg` appended to every call.
            let gsR := gs.map (fun g =>
              { g with formals := g.formals ++ g.regs.map (fun r => File.regBaseName r.name) })
            match File.resolveProg gsR p with
            | .error e => IO.println s!"{nm}: INTERNAL — cannot resolve its own output: {e}"
            | .ok rp =>
            let claims : List (String × FormalRV.QEC.Parametric.IdxExpr) :=
              [ ("merges",   .lit (Resource.progMerges env0 rp))
              , ("extracts", .lit (Decode.progExtracts env0 rp))
              , ("decodes",  .lit (Decode.progDecodes env0 rp))
              , ("allocs",   .lit (Resource.progAllocs env0 rp))
              , ("magic",    .lit (Resource.progMagic env0 rp)) ]
            let out := renderFile
              { base with prog := p, gadgets := gs, anc := AncBand.normIdx ancE, cbits := AncBand.normIdx cE,
                          types := tys, regs := qregs, claims := claims }
            IO.FS.writeFile s!"FormalRV/QEC/Exercises/{nm}.qec" out
            let gn := gs.foldl (fun a g => a + QECProg.nodes g.body) 0
            IO.println s!"{nm}: PROGRAM  nodes={QECProg.nodes p}, {gs.length} gadgets(nodes={gn})  {verdictOf out}"
            prog := prog + 1
            if (File.parseQecFile out).toOption.isSome then okp := okp + 1
  IO.println ""
  IO.println s!"--- {prog} programs | {lib} libraries | {refused} refused  =  \
{prog + lib + refused} / {jobs.length} written ---"
  IO.println s!"--- ★ OF THOSE, {okp} / {prog + lib} PARSE BACK.  A file the reader refuses is \
NOT an artifact, however many of them there are. ---"
