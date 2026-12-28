import FormalRV.QParamQEC.File.Checks

/-!
# The parametric `.qec` reader: line readers and the block reader

Line-level readers for the productions the existing `Parser` cannot reach (`parseHeaderE`,
`parseForE`, `parsePredE`, ...); the reader's state (`RState`: what flows down into a nested block
and is restored, what flows through, what accumulates); the leaf statements (`readStmt`), whose
dispatch order matters because a gadget call matches anything ending in `)`; and the block reader
`readBlockAt`, which returns the unconsumed remainder.
-/

namespace FormalRV.QParamQEC.File

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog FormalRV.QParamQEC.Parser

/-! ## §10. Line-level readers for the productions the existing `Parser` cannot reach.

`Parser.parseFamily` forces a numeral count, `ParserProgram.parseHeader` forces numeral widths and
`Statements.extractStmt`/`decodeStmt`/`magicStmt` all take a `Nat` and wrap it in `.lit`.  Each of
those is a `Nat` where this grammar has an `IdxExpr`, so each needs its own reader here.  Everything
that is not a `Nat`/`IdxExpr` mismatch — `parseCode`, `parseDeclaredParams`, `unbracket`, `clean` —
is reused rather than rewritten. -/

-- `parseFamilyE` — `Q : 3*n x rotatedSurface[[9,1,3]]` — was deleted here.  It read the
--   Pre-§0b `codes:` line, the one that named a register and a count together; §0b split that into
--   a type registry (`parseCodeType`) plus a per-unit register list (`parseRegDecl`), and this
--   reader was left behind with zero call sites in the whole tree.  It came up because `FamilyE`
--   gained its §0c `stab` field and this was the one site that would have had to write `none` into
--   it — i.e. the one site that would have manufactured a family with no declared basis, which
--   `resolveRegs` exists to refuse.  Deleting beats updating: by consumer count it was already
--   dead, and keeping it would have kept a second, weaker way to build a `FamilyE`.

/-- Strip a trailing `uses c: N, anc: M, q: K` declaration.

Every gadget and program header now declares its totals, at the owner's instruction: *"this is
helpful for reviewing/checking our SSA convention/index bounding, also helpful for our resource
verification."*  Because it is a suffix, every production that looked at the end of a header line
saw it instead of what it was looking for — and the gadget header did something worse than refuse
(see `parseGadgetHeader`). -/
def dropUsesE (t : String) : String :=
  match t.splitOn " uses " with
  | head :: _ :: _ => head.trimAscii.copy
  | _ => t

/-- Split a `program[…] (regs):` header into its bracketed fields and its register list.
The register list is optional in the syntax and required by `checkHeader`, so a file that omits
it is refused with a message about registers rather than about brackets. -/
def splitProgHeader (l : String) : Option (String × String) :=
  if !(l.startsWith "program[" && l.endsWith ":") then none else
  let t := (l.dropEnd 1).copy.trimAscii.copy          -- drop the trailing `:`
  let cs := t.toList
  -- The header's `]` is found by depth.  `ppmrot.qec` writes
  --   `program[q: 1, c: synthBits[j+1], anc: synthAnc[j+1]]:` — the fields themselves contain
  --   brackets, so `splitOn "]"` truncates them after the first table read and `anc:` disappears
  --   without an error.  Same hazard as `parseRegDecl`; same fix.
  let rec close : List Char -> Nat -> Nat -> Option Nat
    | [], _, _ => none
    | c :: rest, d, j =>
        if c == '[' then close rest (d + 1) (j + 1)
        else if c == ']' then (if d == 0 then some j else close rest (d - 1) (j + 1))
        else close rest d (j + 1)
  match close (cs.drop 8) 0 0 with
  | none => none
  | some off =>
      let fields := String.ofList ((cs.drop 8).take off)
      -- The `uses` suffix comes off before the `endsWith ")"` test.  A header now reads
      --   `program[q: 3, c: 3] (Q[1] Q) uses c: 1, anc: 10, q: 3:`, whose tail starts with `(`
      --   and ends with `3`, so this returned `""` and the file was refused for declaring no
      --   registers — the one thing the line demonstrably did declare.
      let tail := dropUsesE ((String.ofList (cs.drop (8 + off + 1))).trimAscii.copy)
      let regs :=
        if tail.startsWith "(" && tail.endsWith ")" then ((tail.drop 1).toString.dropEnd 1).copy
        else ""
      some (fields, regs)

/-- `program[q: E, c: E, anc: E] (Surface[N] P):` — the widths as `IdxExpr`s.
`Parser.parseHeader` reads the same line with `toNat?` and so cannot see `q: 3*n`. -/

def parseHeaderE (l : String) : Option (IdxExpr × IdxExpr × IdxExpr) :=
  match splitProgHeader l with
  | none => none
  | some (inner, _) =>
  let fields := splitTop ',' inner
  let get (k : String) : Option IdxExpr :=
    (fields.find? (fun f => f.startsWith (k ++ ":"))).bind
      (fun f => parseIdx (f.drop (k.length + 1)).toString)
  -- `anc` is optional, and its absence means zero.  The emitter omits a field whose value is
  --   absent rather than writing `anc: 0`, so demanding all three refused every program that
  --   allocates no ancilla patches at the top level.  `q` and `c` stay mandatory.
  -- `ancilla:` is the spelling; `anc:` is accepted only so the shipped corpus keeps
  --   parsing.  Owner: *"Please use ancilla directly, not anc!"*
  -- `data:` is the field name, after the register it counts; `q:` is accepted so
  --   the shipped corpus and `.prog` keep parsing.
  -- At the QEC layer the field counts code blocks, so `LogicData:` is its name;
  -- `data:` and `q:` are read too, for the shipped corpus and for `.prog`.
  match ((get "LogicData").orElse (fun _ => (get "data").orElse (fun _ => get "q"))),
        get "c" with
  | some q, some c =>
      some (q, c,
        ((get "LogicalAncilla").orElse (fun _ =>
          (get "ancilla").orElse (fun _ => get "anc"))).getD (.lit 0))
  | _, _ => none

/-- `rounds=3*n` — the symbolic twin of `Parser.parseRounds`. -/
def parseRoundsE (s : String) : Option IdxExpr :=
  let t := s.trimAscii.copy
  if t.startsWith "rounds=" then parseIdx (t.drop 7).toString else none

/-- `c[e]` — one outcome slot, spelled exactly as `Render.cslotOf` prints it. -/
def parseCSlot (s : String) : Option IdxExpr :=
  let t := s.trimAscii.copy
  if t.startsWith "c[" && t.endsWith "]" then parseIdx
    ((t.drop 2).toString.dropEnd 1).copy else none

/-- The corridor a `request` presents.  `route[r,c0,w)` keeps the row (a corridor's row is what
distinguishes it from the ancilla band, `routeRegionOf` in `FormalRV/QParamQEC/Render.lean`);
`anc[lo,hi)` is read into row 2, which is the routing band by the same declared convention. -/
def parseRouteE (s : String) : Option RegionE :=
  let t := s.trimAscii.copy
  if t.startsWith "route[" && t.endsWith ")" then
    match splitTop ',' ((t.drop 6).toString.dropEnd 1).copy with
    | [r, c0, w] => do
        let re ← parseIdx r.trimAscii.copy
        let ce ← parseIdx c0.trimAscii.copy
        let we ← parseIdx w.trimAscii.copy
        some (RegionE.rect re ce we)
    | _ => none
  else (parseRangeE "anc" t).map (fun rg => RegionE.rect (.lit 2) rg.lo (.sub rg.hi rg.lo))

/-- The ancilla band an `alloc` opens.

The width is built as `.sub hi lo`, literally.  `Render.halfOpen` (`FormalRV/QParamQEC/Render.lean`)
recovers `hi` exactly when the width is that difference and writes `lo + w` otherwise — the same
number, a different `IdxExpr`, and no normaliser may be used to make the two one. -/
def ancRegionE (r : RangeE) : RegionE := .rect (.lit 1) r.lo (.sub r.hi r.lo)

/-- `for LO <= v < HI:`.  `≤` is normalised before the split, exactly as the `.prog` and
`.sysprog` readers do: splitting on `"<"` without normalising made the Unicode form yield three
parts and refused every corpus file. -/
def parseForE (l : String) : Option (String × IdxExpr × IdxExpr) :=
  let t := l.trimAscii.copy
  if !(t.startsWith "for " && t.endsWith ":") then none else
  let body := ((t.drop 4).toString.dropEnd 1).copy.replace "≤" "<="
  match body.splitOn "<" with
  | [lo, mid, hi] =>
      let m := mid.trimAscii.copy
      if !m.startsWith "=" then none else do
        let l' ← parseIdx lo.trimAscii.copy
        let h  ← parseIdx hi.trimAscii.copy
        some ((m.drop 1).toString.trimAscii.copy, l', h)
  | _ => none

/-- **`if <a> REL <b>:` as an Iverson bracket.**  The six relations `Render.RelOp` prints
(`RelOp`, `RelOp.negStr` in `FormalRV/QParamQEC/Render.lean`) and nothing else.

`>=`/`>`/`!=` are the negations of the three brackets §3 defines, not three more brackets.
`notI (ltI a b)` is the term `Render.guardOf` reads back as `b - a < 1` — the same term, the same
value, and it round-trips exactly, which `x >= y` would not.

`<=` must be tried before `<` and `!=` before `=`, because `"a <= b".splitOn "<"` yields two
parts and would be accepted as `a < (= b)` — no, as `a` and `= b`, whose right half then fails to
parse.  A refusal, but for the wrong reason and on the wrong operator. -/
def parsePredE (s : String) : Option IdxExpr :=
  let t := (s.trimAscii.copy.replace "≤" "<=").replace "≥" ">="
  let mk : String → IdxExpr → IdxExpr → Option IdxExpr := fun op a b =>
    if op == "<=" then some (leI a b)
    else if op == ">=" then some (notI (ltI a b))
    else if op == "!=" then some (notI (eqI a b))
    else if op == "<" then some (ltI a b)
    else if op == ">" then some (notI (leI a b))
    else if op == "=" then some (eqI a b)
    else none
  let one : String → Option IdxExpr := fun op =>
    match t.splitOn op with
    | [aS, bS] => do
        let a ← parseIdx aS.trimAscii.copy
        let b ← parseIdx bS.trimAscii.copy
        mk op a b
    | _ => none
  ["<=", ">=", "!=", "<", ">", "="].foldl
    (fun acc op => match acc with | some e => some e | none => one op) none

/-- The binder stack a `callProg ln formals args` introduces, outermost first.

It must mirror `callProg` (§3) exactly — snapshots first, then formals, both in `List.range`
order, because `callProg`'s two `foldr`s put `k = 0` outermost.  A stack in any other order would
evaluate a gadget's obligations under the wrong bindings and report a plausible number. -/
def callBinders (ln : Nat) (formals : List String) (args : List IdxExpr) :
    List (String × IdxExpr × IdxExpr) :=
  let n := formals.length
  let snap : Nat → String := fun k => s!"#a{ln}${k}"
  (List.range n).map (fun k =>
      let a := args.getD k (.lit 0)
      (snap k, a, IdxExpr.add a (.lit 1)))
    ++ (List.range n).map (fun k =>
      let s : IdxExpr := .var (snap k)
      (formals.getD k "_", s, IdxExpr.add s (.lit 1)))

/-- A merge binding names a **declared** type.  Owner: *"you should declare code type
`mergedSurface[[18,1,3]]` in the code declaration"*.  Repeating `[[n,k,d]]` at every merge site
stated the same parameters many times, so they could disagree; `codes:` states them once and a type
it does not list is refused.  `n` is still checked against the operands by `obMergedN` — the
declaration moved, the obligation did not. -/
def mergedTy (tys : List CodeType) (nm : String) : Except String (String × Nat × Nat) :=
  match tys.find? (fun t => t.tyName == nm.trimAscii.copy) with
  | some t => .ok (t.tyName, t.n, t.k)
  | none => .error s!"merge binds code type `{nm.trimAscii.copy}`, which the `codes:` section does not declare"

/-! ## §11. The reader's state.

`live`, `merges` and `binders` flow down into a nested block and are restored on the way out.
`lastExt` flows through.  `obs`, `cExt`, `aExt` and `tabs` accumulate globally. -/

structure RState where
  /-- `alloc` scopes enclosing this line, outermost first. -/
  live    : List RangeE := []
  /-- Seams open at this line. -/
  merges  : List OpenMerge := []
  /-- Loop / `if` / call binders enclosing this line, outermost first. -/
  binders : List (String × IdxExpr × IdxExpr) := []
  /-- The range the preceding `extract` wrote — what C5 holds `decode` to. -/
  lastExt : Option RangeE := none
  obs     : List Oblig := []
  cExt    : List Extent := []
  aExt    : List Extent := []
  /-- `(line, table name)` for every `IdxExpr.arr` the file reads — C10's evidence. -/
  tabs    : List (Nat × String) := []

instance : Inhabited RState := ⟨{}⟩

/-- A gadget, plus the obligations its body owes.

**A gadget's checks cannot run where it is written.**  Its formals are unbound there, and an
unbound name evaluates to `0` — so checking a gadget body at its declaration would check it at
`base = 0` and report success for every call.  The obligations are therefore recorded and re-emitted
at each call site under `callBinders`, which is where the formals have values. -/
structure GadgetR where
  gad  : Gadget
  obs  : List Oblig := []
  cExt : List Extent := []
  aExt : List Extent := []
  tabs : List (Nat × String) := []

/-- What a block is read against: the `codes:` families and the gadgets declared earlier.
**C8 is structural**: the table holds only gadgets already read, so a call can never name a
gadget declared later and expansion terminates. -/
structure ReadCtx where
  /-- The file's `codes:` type registry — a merge binding names a type declared there rather
  than repeating `[[n,k,d]]` inline.  Owner: *"you should declare code type mergedSurface[[18,1,3]]
  in the code declaration"*. -/
  types   : List CodeType := []
  /-- The registers this unit declares — the program's, or one gadget's.  Not the file's: that is
  the whole point of §0b. -/
  fams    : List FamilyE
  /-- Each declared register's patch base: a prefix sum for the program, a `Pbase` formal for a
  gadget. -/
  bases   : RegBases
  gadgets : List GadgetR

def noteTabs (ln : Nat) (es : List IdxExpr) (st : RState) : RState :=
  { st with tabs := st.tabs ++ (es.flatMap arrNamesOf).map (fun nm => (ln, nm)) }

/-- The indent of the next line, or `0` — `0` can never open a block, so an empty remainder reads as
"no body" without a special case. -/
def nextInd : Lines → Nat
  | (_, j, _) :: _ => j
  | [] => 0

/-! ## §12. The leaf statements.

**Dispatch order is the hazard.**  A gadget call matches "anything ending in `)`", and
`extract … -> c[lo,hi)`, `decode … c[lo,hi)`, `magic … -> anc[lo,hi)` and `ppmrotQEC(…) …` all end
in `)`.  Every keyword production is therefore tested before the call, and the call is last.
`.qppm`'s `parseBlock` in `FormalRV/QParamPPM/File.lean` records this defect class from the other
side. -/
def readStmt (C : ReadCtx) (st : RState) (ln : Nat) (l : String) :
    Except String (QECProg × RState) :=
  if l.startsWith "extract " then
    match ((l.drop 8).toString).splitOn "->" with
    | [lhs, rngS] =>
      match wsTop lhs with
      | [addrS, rndS] =>
        match parseAddrE addrS, parseRoundsE rndS, parseRangeE "c" rngS with
        | some ad, some rr, some cr =>
            -- §1b.  The address and the syndrome band were already parsed and checked here
            --    and then dropped on the floor; now they ride in the node.
            .ok (QECProg.stmt (QECStmt.extract rr
                   (some ⟨⟨ad.family, ad.block, ad.logical⟩, ⟨cr.lo, cr.hi⟩⟩)),
                 noteTabs ln [ad.block, ad.logical, rr, cr.lo, cr.hi]
                   { st with
                     obs  := st.obs ++ [obRange ln st.binders "c" cr,
                                        obExtract ln st.binders st.merges ad rr cr],
                     cExt := st.cExt ++ [⟨ln, st.binders, cr.hi⟩],
                     lastExt := some cr })
        | _, _, _ => .error s!"line {ln}: expected `extract addr rounds=E -> c[lo,hi)`"
      | _ => .error s!"line {ln}: expected `extract addr rounds=E -> c[lo,hi)`"
    | _ => .error s!"line {ln}: expected `extract addr rounds=E -> c[lo,hi)`"
  else if l.startsWith "decode " then
    match wsTop ((l.drop 7).toString) with
    | [rndS, rngS] =>
      match parseRoundsE rndS, parseRangeE "c" rngS with
      | some rr, some cr =>
        match st.lastExt with
        | none =>
            .error s!"line {ln}: `decode` with no preceding `extract` — there is no syndrome to submit"
        | some prev =>
            .ok (QECProg.stmt (QECStmt.decode rr (some ⟨cr.lo, cr.hi⟩)),
                 noteTabs ln [rr, cr.lo, cr.hi]
                   { st with obs := st.obs ++ [obDecode ln st.binders prev cr] })
      | _, _ => .error s!"line {ln}: expected `decode rounds=E c[lo,hi)`"
    | _ => .error s!"line {ln}: expected `decode rounds=E c[lo,hi)`"
  -- `magic`, not `syscall magic`: the owner's spelling for this surface.
  else if l.startsWith "ppmrotQEC(" then
    let body := (l.drop 10).toString
    match closeIdx body.toList 0 0 with
    | none => .error s!"line {ln}: `ppmrotQEC(` has no matching `)`"
    | some j =>
      let angle := (String.ofList (body.toList.take j)).trimAscii.copy
      let after := (String.ofList (body.toList.drop (j + 1))).trimAscii.copy
      if !angle.startsWith "pi/2^" then
        .error s!"line {ln}: expected `ppmrotQEC(pi/2^E)`, got angle `{angle}`"
      else match parseIdx (angle.drop 5).toString with
      | none => .error s!"line {ln}: bad rotation depth in `{angle}`"
      | some depth =>
      match after.splitOn " with " with
      | [facS, tailS] =>
        match tailS.splitOn " magic states " with
        | [mS, rngsS] =>
          match wsTop rngsS with
          | [ancS, cS] =>
            match parseFactorsE facS, parseIdx mS.trimAscii.copy,
                  parseRangeE "anc" ancS, parseRangeE "c" cS with
            | some fac, some m, some ar, some cr =>
              if fac.isEmpty then
                .error s!"line {ln}: `ppmrotQEC` measures nothing"
              else
                let scopes := st.live ++ [ar]
                let inner : QECProg :=
                  seqAll [ .stmt (QECStmt.magic .tState (.lit 1)),
                           .stmt (QECStmt.mergeOp (targetAt C.bases fac)),
                           .stmt (QECStmt.extract (.lit 1)),
                           .stmt (QECStmt.decode (.lit 1)),
                           .stmt QECStmt.split ]
                -- The binder is `#`-prefixed and therefore unwritable: no source line can name
                --   it (`clean` strips from `#`), so the desugaring cannot capture a user index.
                let loopV := s!"#p{ln}"
                let bs := st.binders ++ [(loopV, IdxExpr.lit 0, m)]
                let prog : QECProg :=
                  seqAll [ .stmt (QECStmt.alloc (ancRegionE ar)),
                           QECProg.forRange loopV (.lit 0) m inner,
                           .stmt QECStmt.free ]
                let ckOb : Oblig :=
                  { line := ln, binders := st.binders,
                    test := fun _ D aenv env =>
                      match fac.head? with
                      | none => none
                      | some f0 =>
                        let a : Addr :=
                          ⟨f0.2.family, f0.2.block.eval env aenv, f0.2.logical.eval env aenv⟩
                        match (if addrOK D a then codeOf D a else none) with
                        | none => some s!"`ppmrotQEC` measures `{a.family}[{a.block}][{a.logical}]`, which is not a legal address"
                        | some cd =>
                          let need := m.eval env aenv * checkCount cd
                          let have' := cr.hi.eval env aenv - cr.lo.eval env aenv
                          if have' != need then
                            some s!"`ppmrotQEC` writes {have'} syndrome bits but {m.eval env aenv} rounds x {checkCount cd} checks needs {need}"
                          else none }
                .ok (prog,
                     noteTabs ln ([depth, m, ar.lo, ar.hi, cr.lo, cr.hi]
                                   ++ fac.flatMap (fun p => [p.2.block, p.2.logical]))
                       { st with
                         obs := st.obs
                                 ++ [obRange ln st.binders "anc" ar, obRange ln st.binders "c" cr]
                                 ++ fac.map (fun p => obAddr ln bs "`ppmrotQEC`" p.2)
                                 ++ [obCovered ln bs scopes "`ppmrotQEC`'s seam" ar, ckOb]
                         cExt := st.cExt ++ [⟨ln, st.binders, cr.hi⟩]
                         aExt := st.aExt ++ [⟨ln, st.binders, ar.hi⟩]
                         lastExt := none })
            | _, _, _, _ =>
              .error s!"line {ln}: expected `ppmrotQEC(pi/2^E) <factors> with E magic states anc[lo,hi) c[lo,hi)`"
          | _ => .error s!"line {ln}: expected `… anc[lo,hi) c[lo,hi)` after `magic states`"
        | _ => .error s!"line {ln}: expected `… with E magic states …`"
      | _ => .error s!"line {ln}: expected `… with E magic states …`"
  -- An **unscoped** `request route[r,c0,w)` and its `release`.
  --
  -- A corridor's lifetime is not a subtree.  `Lower.measBlock` emits
  --   `request … merge … extract … decode … split … release`, so the `release` is a sibling of the
  --   request an arbitrary distance down the `seq` spine, exactly as `free` is for `alloc`.  The
  --   scoped `request …:` form covers the case where it happens to nest; this covers the case the
  --   lowering actually produces, and `Render.stmtItems` already prints both as leaves.
  -- Routing is not part of this language: `request route[…)` and `release` are refused in a
  --    `.qec` file.  A corridor is a floorplan concern; a `.qec` says which logical operators are
  --    measured and on which blocks, and the router that realises them is the system VM's
  --    concern — the same division the `magic` line draws (where the state came from is not
  --    stated here either).  `QECStmt.request`/`.release` remain kernel constructors: the
  --    reference monitor still models grants, and `ResourceKernel.canMerge` still demands one.
  -- `<count> magic <species> -> anc[lo,hi)`: the count reads first, as in the
  --   `ppmrotQEC … with E magic states` production.
  --
  -- Dispatch: this arm comes after `ppmrotQEC(`.  A `ppmrot` line contains ` magic ` too
  --   (`with E magic states`), so a test on ` magic ` alone would swallow it — the same
  --   "dispatch order is the hazard" this section opens with.
  else if (l.splitOn " magic ").length == 2 && (l.splitOn "->").length == 2 then
    match l.splitOn "->" with
    | [lhs, ancS] =>
      match lhs.splitOn " magic " with
      | [cS, kS] =>
        let kind : Option MagicKind :=
          if kS.trimAscii.copy == "|T>" then some .tState
          else if kS.trimAscii.copy == "|CCZ>" then some .cczState else none
        match kind, parseIdx cS.trimAscii.copy, parseRangeE "anc" ancS with
        | some kk, some cc, some ar =>
            if cc == IdxExpr.lit 0 then
              .error s!"line {ln}: `magic` draws ZERO states — a draw of nothing is not a draw"
            else
              .ok (QECProg.stmt (QECStmt.magic kk cc (some ⟨ar.lo, ar.hi⟩)),
                   noteTabs ln [cc, ar.lo, ar.hi]
                     { st with obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                                 obCovered ln st.binders st.live "`magic`" ar] })
        | _, _, _ => .error s!"line {ln}: expected `<count> magic |T> -> anc[lo,hi)`"
      | _ => .error s!"line {ln}: expected `<count> magic |T> -> anc[lo,hi)`"
    | _ => .error s!"line {ln}: expected `<count> magic |T> -> anc[lo,hi)`"
  else if l.startsWith "request " || l == "release" then
    .error s!"line {ln}: `{l}` — routing is not expressible in a `.qec` file. A corridor is a floorplan concern; this layer states which logical operators are measured, and the router is the system VM's problem."
  -- An **unscoped** `alloc anc[lo,hi)` — allocated, and not freed.
  --
  -- This is not a convenience, and it is not a second spelling of the scoped form.  A `|Y+⟩`
  --    ancilla must stay live until the gadget that consumes it measures it, and the `.qppm` does
  --    not say when that is — all 1,012 preparations name the same site.  `Lower.lean` §H makes
  --    the call in as many words: freeing immediately under-states `progPeakTiles`, "which is the
  --    forbidden direction", so the `free` is deliberately not emitted and `Drops.yPrepUnfreed`
  --    counts the imbalance.  `Render` already prints such an `.alloc` flat and colon-less, on
  --    purpose.  The reader simply had no production for it, so the one shape the lowering is
  --    required to produce was the one shape the language could not read.
  --
  -- The obligations are the scoped form's, minus the scope: the range is still checked and still
  --   contributes to `aExt`, so the `anc:` header still has to account for it.  What is absent is
  --   `st.live`, and that is the truth — nothing closes over this patch.
  -- A flat `split` — the closer of a flat merge (owner: no indentation, no `:`).  Both the bare
  --   form and the corpus's `Z[…] Z[…] = split T0`, which names what the seam yields.
  else if l == "split" || (l.splitOn " = split ").length == 2 then
    .ok (QECProg.stmt QECStmt.split, { st with merges := st.merges.dropLast })
  -- A flat `mergeBatchHR`: the hypergraph gadget (main.tex:439).  Same shape as `mergeBatch`,
  --   same node, same costs — it differs only in which non-interference condition is checked:
  --   C11′ (pairwise logical disjointness + the ancilla floor) instead of C11 (pairwise physical
  --   support disjointness).  Tested first: `" = mergeBatch "` demands a space after the word,
  --   so `mergeBatchHR` cannot match it — but ordering it first keeps that independent of a future
  --   edit to either pattern.
  else if (l.splitOn " = mergeBatchHR ").length == 2 then
    match (l.splitOn " with ") with
    | [lhs, ancS] =>
      match lhs.splitOn " = mergeBatchHR " with
      | [decl, tgtsS] =>
        match wsTop decl with
        | [tyS, nmS] =>
          match (tgtsS.splitOn " & ").mapM parseFactorsE, parseRangeE "anc" ancS,
                mergedTy C.types tyS with
          | some tgts, some ar, .ok dp =>
            if tgts.isEmpty || tgts.any List.isEmpty then
              .error s!"line {ln}: a `mergeBatchHR` target measures nothing"
            -- §0b: a unit addresses only the registers its signature declares.
            else match unknownReg C.bases "`mergeBatchHR`" (tgts.flatMap id) with
            | some e => .error s!"line {ln}: {e}"
            | none =>
              let addrs := (tgts.flatMap id).map Prod.snd
              .ok (QECProg.stmt (QECStmt.mergeBatch (tgts.map (targetAt C.bases))),
                   noteTabs ln ([ar.lo, ar.hi] ++ addrs.flatMap (fun a => [a.block, a.logical]))
                     { st with
                       merges := st.merges ++ [⟨nmS.trimAscii.copy, addrs⟩],
                       obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                         obCovered ln st.binders st.live "`mergeBatchHR`" ar,
                                         obMergedN ln st.binders dp.2.1 addrs,
                                         obMergedK ln st.binders dp.2.2 tgts]
                               ++ addrs.map (fun a => obAddr ln st.binders "`mergeBatchHR`" a)
                               ++ [obBatchLogicalDisjoint ln st.binders C.fams ar tgts,
                                   obBatchIndep    ln st.binders tgts] })
          | _, _, _ =>
            .error s!"line {ln}: expected `<Type> T = mergeBatchHR <F> & <F> with anc[lo,hi)`"
        | _ => .error s!"line {ln}: expected `<Type> <name> = mergeBatchHR …`"
      | _ => .error s!"line {ln}: expected `<Type> <name> = mergeBatchHR …`"
    | _ => .error s!"line {ln}: expected `… with anc[lo,hi)`"
  -- A flat `mergeBatch`: `<Type> T0 = mergeBatch <F> & <F> with anc[lo,hi)` — no trailing `:`.
  --   The ground reader is indentation-blind (`Parser.logicalLines` trims), so §13's block form
  --   is unreadable there and `qec_def` could bind no file containing a batch.  The flat form is
  --   the shape both readers agree on, exactly as it already is for `merge` below — and measured,
  --   File.lean had no flat batch either, so `line N: unknown statement` was the answer on both
  --   rails.  The block form is not removed: it stays the form a `for`/`if` body nests under.
  --   No dispatch collision: the block form is tried first in `readBlockAt` and requires a
  --   trailing `:`; the call production requires a `(`, and a batch line has none.
  else if (l.splitOn " = mergeBatch ").length == 2 then
    match (l.splitOn " with ") with
    | [lhs, ancS] =>
      match lhs.splitOn " = mergeBatch " with
      | [decl, tgtsS] =>
        match wsTop decl with
        | [tyS, nmS] =>
          match (tgtsS.splitOn " & ").mapM parseFactorsE, parseRangeE "anc" ancS,
                mergedTy C.types tyS with
          | some tgts, some ar, .ok dp =>
            if tgts.isEmpty || tgts.any List.isEmpty then
              .error s!"line {ln}: a `mergeBatch` target measures nothing"
            -- §0b: a unit addresses only the registers its signature declares.
            else match unknownReg C.bases "`mergeBatch`" (tgts.flatMap id) with
            | some e => .error s!"line {ln}: {e}"
            | none =>
              let addrs := (tgts.flatMap id).map Prod.snd
              .ok (QECProg.stmt (QECStmt.mergeBatch (tgts.map (targetAt C.bases))),
                   noteTabs ln ([ar.lo, ar.hi] ++ addrs.flatMap (fun a => [a.block, a.logical]))
                     { st with
                       merges := st.merges ++ [⟨nmS.trimAscii.copy, addrs⟩],
                       obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                         obCovered ln st.binders st.live "`mergeBatch`" ar,
                                         obMergedN ln st.binders dp.2.1 addrs,
                                         obMergedK ln st.binders dp.2.2 tgts]
                               ++ addrs.map (fun a => obAddr ln st.binders "`mergeBatch`" a)
                               ++ [obBatchDisjoint ln st.binders C.fams tgts,
                                   obBatchIndep    ln st.binders tgts] })
          | _, _, _ =>
            .error s!"line {ln}: expected `<Type> T = mergeBatch <F> & <F> with anc[lo,hi)`"
        | _ => .error s!"line {ln}: expected `<Type> <name> = mergeBatch …`"
      | _ => .error s!"line {ln}: expected `<Type> <name> = mergeBatch …`"
    | _ => .error s!"line {ln}: expected `… with anc[lo,hi)`"
  -- A flat merge: `<Type> T0 = merge <factors> with anc[lo,hi)` — no trailing `:`.
  else if (l.splitOn " = merge ").length == 2 then
    match (l.splitOn " with ") with
    | [lhs, ancS] =>
      match lhs.splitOn " = merge " with
      | [decl, facS] =>
        match wsTop decl with
        | [tyS, nmS] =>
          match parseFactorsE facS, parseRangeE "anc" ancS, mergedTy C.types tyS with
          | some fac, some ar, .ok dp =>
            if fac.isEmpty then .error s!"line {ln}: `merge` measures nothing"
            else match unknownReg C.bases "`merge`" fac with
            | some e => .error s!"line {ln}: {e}"
            | none =>
              let addrs := fac.map Prod.snd
              .ok (QECProg.stmt (QECStmt.mergeOp (targetAt C.bases fac)
                     (some ⟨dp.1, nmS.trimAscii.copy, dp.2.1, dp.2.2, ⟨ar.lo, ar.hi⟩⟩)),
                   noteTabs ln ([ar.lo, ar.hi] ++ addrs.flatMap (fun a => [a.block, a.logical]))
                     { st with
                       merges := st.merges ++ [⟨nmS.trimAscii.copy, addrs⟩],
                       obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                         obCovered ln st.binders st.live "`merge`" ar,
                                         obMergedN ln st.binders dp.2.1 addrs,
                                      -- One product, so `t = 1` — today's rule, unchanged.
                                      obMergedK ln st.binders dp.2.2 [fac]]
                               ++ addrs.map (fun a => obAddr ln st.binders "`merge`" a) })
          | _, _, _ => .error s!"line {ln}: expected `<Type> T = merge <factors> with anc[lo,hi)`"
        | _ => .error s!"line {ln}: expected `<Type> <name> = merge …`"
      | _ => .error s!"line {ln}: expected `<Type> <name> = merge …`"
    | _ => .error s!"line {ln}: expected `… with anc[lo,hi)`"
  -- `release_ancilla` is a system-layer instruction and has no `.qec` spelling.  The `.qec`
  --   states what is allocated and what is done with it; when the qubits stop being live is the
  --   VM layer's question, and R2 derives it there from the magic injection it is already
  --   lowering.  Keeping it out of this language lets `LogicalAncilla` stay a purely logical
  --   declaration.
  else if l == "free" || l.startsWith "release_ancilla" then
    .error s!"line {ln}: `free`/`release_ancilla` is not part of this language — `alloc` is a flat declaration and the `anc:` header states the total.  Liveness is stated at the SYSTEM layer, where `release_ancilla count=N ancilla[b]` is an instruction.  Remove it."
  else if False then
    -- The closer of a flat `alloc`, an ordinary statement like every other (this branch is
    --   unreachable: `free` is refused above).
    -- It pops `st.live`.  The scope of a band is the alloc/free interval, stated by the text
    --   rather than by nesting, and `obCovered` refuses a `merge`/`magic` naming a band no
    --   `alloc` holds.
    .ok (QECProg.stmt QECStmt.free, { st with live := st.live.dropLast })
  else if l.startsWith "alloc " then
    match parseRangeE "anc" ((l.drop 6).toString) with
    | none => .error s!"line {ln}: expected `alloc anc[lo,hi)` or `alloc anc[lo,hi):`"
    | some r =>
        .ok (QECProg.stmt (QECStmt.alloc (ancRegionE r)),
             noteTabs ln [r.lo, r.hi]
               { st with live := st.live ++ [r],
                         obs  := st.obs ++ [obRange ln st.binders "anc" r],
                         aExt := st.aExt ++ [⟨ln, st.binders, r.hi⟩] })
  -- The call, last — everything ending in `)` reaches here.
  else if l.endsWith ")" && (l.splitOn "(").length ≥ 2 then
    -- Split on the **first** `(` only.  `splitOn "("` cuts at every one, so an argument that
    --   needs parentheses — `(a + b)*c`, which `IdxExpr.fmt` emits whenever precedence demands —
    --   yields three parts and the call is refused.  `.qppm`'s `parseCall` found this by parsing
    --   its own printer's output.
    match l.trimAscii.copy.splitOn "(" with
    | nm :: tl@(_ :: _) =>
      let argsS := String.intercalate "(" tl
      let args0 := (splitTop ',' (argsS.dropEnd 1).copy).filter (fun x => !x.isEmpty)
      -- §0b.  An argument is an index expression **or a register name**.  A register is passed
      --    By name and resolves to its base in the CALLER's scope — which is exactly what the
      --    callee's synthesised `<Name>base` formal expects.  The register table is consulted
      --    First: a bare identifier that names a register in scope is that register, not a
      --    variable that happens to share its spelling.
      match C.gadgets.find? (fun g => g.gad.name == nm.trimAscii.copy) with
      | none =>
          .error s!"line {ln}: call to `{nm.trimAscii.copy}`, which no `gadget` declared EARLIER in this file defines"
      | some g =>
        let nAll := g.gad.formals.length
        let nReg := g.gad.regs.length
        if args0.length != nAll then
          .error s!"line {ln}: `{nm.trimAscii.copy}` takes {nAll} arguments but {args0.length} were given"
        else
        -- §0b′.  **The register arguments are checked here, and nowhere else can check them.**
        --
        -- A gadget body is read once, against its own signature: `C.fams` inside the body is the
        -- gadget's register list, `C.bases` is `Pbase`/`Qbase`, and every obligation the body owes
        -- is recorded against those formals.  So the two facts a `mergeBatch` in that body silently
        -- Assumes — that two register formals name two different blocks, and that `P`'s declared
        -- code type is the one whose basis its supports should be read in — are facts about the
        -- Call, not about the body.  They cannot be discharged where the body is written (the
        -- formals have no values there, and `IdxExpr.eval` reads them as `0`), and they are not
        -- visible after `QECProg.call` is built (its arguments are `IdxExpr`s: a register has
        -- already become a base and its name is gone).  This is the one point where both are known.
        --
        -- And it is a **syntactic** refusal, not an `Oblig`.  An obligation under a zero-trip
        --   loop is vacuous at that witness point (§9), so `for 0 <= i < n:` with a point at
        --   `n = 0` would silently un-check every call in the body.  Register arguments are written
        --   text and are the same at every parameter point, so nothing is deferred and nothing can
        --   be skipped.
        --
        -- The register parameters are the last `nReg` formals, because `readTop` builds
        --   `formals := ixs ++ regs.map regBaseName` — one order, stated in one place.
        let regArgs := (args0.drop (nAll - nReg)).map (·.trimAscii.copy)
        match (g.gad.regs.zip regArgs).findSome? (fun (rd, an) =>
                match C.fams.find? (fun f => f.name == an) with
                -- A register parameter fed an ordinary index expression.  `seam(0, 0, P, 0)`
                --   parsed: the `0` became `Qbase`, so the callee addressed `Q[b]` at patch `b`
                --   with no register behind it — a plausible patch index, and its declared type a
                --   fiction.  A register is passed by name (§0b) and this is what enforces it.
                | none =>
                    some s!"line {ln}: `{nm.trimAscii.copy}`'s register parameter `{rd.tyName}[…] {rd.name}` is passed `{an}`, which is not a register this unit declares — a register argument is passed BY NAME, and an index expression there hands the callee a patch base with no block behind it"
                -- **Hole B — type substitution.**  The callee's declared type is the basis
                --   `obBatchDisjoint` reads the physical support of `{rd.name}[b][j]` out of
                --   (`C.fams` inside the body is the CALLEE's register list).  Two `codes:` entries
                --   can build the same code and declare different representatives — `logX[0]` and
                --   its stabilizer multiple — so without this check one token in the gadget's
                --   signature moves a seam from refused to accepted while the program, the body and
                --   the batch all stay byte-identical.  Measured, not supposed.
                | some f =>
                    if f.ty != rd.tyName then
                      some s!"line {ln}: `{nm.trimAscii.copy}` declares its register parameter `{rd.name}` as `{rd.tyName}`, but the caller passes register `{an}`, which is declared `{f.ty}` — a gadget's declared type is the basis every physical-support check inside its body reads, so a substituted type moves the support of `{rd.name}[b][j]` without changing one line of the body"
                    else none) with
        | some e => .error e
        | none =>
        -- **Hole A — register aliasing.**  `BlockKey` is `(family, block)` and inside a gadget
        --   the family is the FORMAL's name, so `Z[P[0][0]]` and `Z[Q[0][1]]` key differently no
        --   matter what the caller passed.  `seam(…, P, P)` therefore read as a two-block seam and
        --   C11 accepted it, while the resolved program put both targets on one block with
        --   overlapping support.  Do not try to fix this by re-keying on `patchAt`: the
        --   `BlockKey` docstring records why a base and a prefix sum were both rejected, and those
        --   reasons stand.  Distinctness here is what makes the key faithful — by induction on call
        --   depth, since the program's own registers are laid out by prefix sum over distinct
        --   names.
        match regArgs.zipIdx.findSome? (fun (an, i) =>
                if (regArgs.take i).contains an then some an else none) with
        | some an =>
            .error s!"line {ln}: `{nm.trimAscii.copy}` is passed register `{an}` for TWO of its register parameters. A gadget's body assumes its register parameters name DIFFERENT blocks — that assumption is what lets a `mergeBatch` inside it read one operator under each formal as physically disjoint — so an aliased call would let a seam overlap itself and be accepted"
        | none =>
        match args0.mapM (fun a =>
                match C.bases.find? (fun p => p.1 == a.trimAscii.copy) with
                | some (_, base) => some base
                | none => parseIdx a) with
        | none => .error s!"line {ln}: bad argument list in `{l}`"
        | some args =>
            let cb := callBinders ln g.gad.formals args
            let bs := st.binders ++ cb
            -- The call survives.  The reader emits `QECProg.call`, not `callProg ln … g.gad.body`,
            --   which would splice the callee in at the call site: the same program, a size that
            --   depends on the parameters, and the gadget's name gone.  `callBinders` is still
            --   needed — the obligations re-emitted at this site must be read with the formals
            --   bound, which is a fact about the check, not about the representation.
            .ok (QECProg.call nm.trimAscii.copy args,
                 noteTabs ln args
                   { st with
                     obs  := st.obs ++ g.obs.map (fun o =>
                               { o with binders := bs ++ o.binders, live := st.live ++ o.live })
                     cExt := st.cExt ++ g.cExt.map (fun e => { e with binders := bs ++ e.binders })
                     aExt := st.aExt ++ g.aExt.map (fun e => { e with binders := bs ++ e.binders })
                     tabs := st.tabs ++ g.tabs })
    | _ => .error s!"line {ln}: expected `name(args)` in `{l}`"
  else .error s!"line {ln}: unknown statement `{l}`"

/-! ## §13. The block reader — one function, an accumulator, and the remainder comes back.

**The unconsumed remainder is returned.**  At PPM a reader that returned `[]` truncated its own
block: every line after a gadget call vanished, all fourteen artifacts silently lost lines
(`Gidney2025` 1158 → 1000), and the emitter's gate could not see it because the dropped
statements were inside gadget bodies and the gadget tally was still exactly right
(`parseCall`, `parseBlock` in `FormalRV/QParamPPM/File.lean`).  This is the single most expensive
defect class on this rail.

**The sibling recursion is an accumulator.**  Written the obvious way — recurse for the rest of
the block, then cons — the descent is once per line, and `GE2021` is 11,082.  `QParamSys` records
that overflowing the elaborator's stack this way took down the largest listing in the corpus.  With
`acc` the sibling call is a tail call and the only genuine recursion left is into a body, whose
depth is the nesting depth.

**Fuel is the remaining line count and running out is an error, not a return.**  `QParamSys`
returns `ok` at fuel `0`; that is safe only because its fuel provably cannot run out, and a reader
that answers `ok` on exhaustion is a reader that truncates silently the day the bound is wrong.

**Over-indentation is refused.**  `.qppm`'s reader accepts it, which means a mis-indented
statement joins the wrong block and the file still parses. -/
def readBlockAt : Nat → Nat → ReadCtx → RState → Lines → List QECProg →
    Except String (List QECProg × RState × Lines)
  | 0, _, _, _, _, _ =>
      .error "block reader ran out of fuel — this is a reader defect, not a file defect"
  | _ + 1, _, _, st, [], acc => .ok (acc.reverse, st, [])
  | f + 1, ind, C, st, (ln, i, l) :: rest, acc =>
    if i < ind then .ok (acc.reverse, st, (ln, i, l) :: rest)
    else if i > ind then
      .error s!"line {ln}: unexpected indentation before `{l}` — expected {ind} spaces, found {i}"
    else
      let cInd := nextInd rest
      let deeper := cInd > i
      -- `else:` reaches here only when no `if` opened at this indent.
      if l == "else:" then
        .error s!"line {ln}: dangling `else` — no `if` opens a block at this indentation"
      else if l.startsWith "for " && l.endsWith ":" then
        match parseForE l with
        | none => .error s!"line {ln}: expected `for LO <= v < HI:`"
        | some (v, lo, hi) =>
          if !deeper then .error s!"line {ln}: `for` has an empty body" else
          match readBlockAt f cInd C
                  (noteTabs ln [lo, hi] { st with binders := st.binders ++ [(v, lo, hi)] })
                  rest [] with
          | .error e => .error e
          | .ok (body, st', rest') =>
            if body.isEmpty then .error s!"line {ln}: `for` has an empty body" else
            readBlockAt f ind C { st' with binders := st.binders } rest'
              (QECProg.forRange v lo hi (seqAll body) :: acc)
      else if l.startsWith "if " && l.endsWith ":" then
        match parsePredE ((l.drop 3).toString.dropEnd 1).copy with
        | none =>
            .error s!"line {ln}: expected `if <a> REL <b>:` with REL one of `<` `<=` `=` `>=` `>` `!=`"
        | some g =>
          if !deeper then .error s!"line {ln}: `if` has an empty body" else
          match readBlockAt f cInd C
                  (noteTabs ln [g] { st with binders := st.binders ++ [(s!"#g{ln}", .lit 0, g)] })
                  rest [] with
          | .error e => .error e
          | .ok (thn, st1, rest1) =>
            if thn.isEmpty then .error s!"line {ln}: `if` has an empty body" else
            match rest1 with
            | (ln2, i2, l2) :: more =>
              if i2 == ind && l2 == "else:" then
                let eInd := nextInd more
                if eInd ≤ i2 then .error s!"line {ln2}: `else` has an empty body" else
                match readBlockAt f eInd C
                        { st1 with binders := st.binders ++ [(s!"#e{ln}", .lit 0, notI g)] }
                        more [] with
                | .error e => .error e
                | .ok (els, st2, rest2) =>
                  if els.isEmpty then .error s!"line {ln2}: `else` has an empty body" else
                  -- `lastExt` is cleared past an `if`: an extract inside a branch need not have
                  --   run, so a later `decode` naming it would be a check that passed by luck.
                  readBlockAt f ind C { st2 with binders := st.binders, lastExt := none } rest2
                    (iteProg ln g (seqAll thn) (seqAll els) :: acc)
              else
                readBlockAt f ind C { st1 with binders := st.binders, lastExt := none } rest1
                  (iteProg ln g (seqAll thn) .skip :: acc)
            | [] =>
              readBlockAt f ind C { st1 with binders := st.binders, lastExt := none } rest1
                (iteProg ln g (seqAll thn) .skip :: acc)
      -- Scoped `alloc` — the `free` is emitted, never written.  An `alloc` whose closer a human
      --   has to remember is an `alloc` a human forgets, and an unfreed patch costs nothing.
      else if l.startsWith "alloc " && l.endsWith ":" then
        match parseRangeE "anc" ((l.drop 6).toString.dropEnd 1).copy with
        | none => .error s!"line {ln}: expected `alloc anc[lo,hi):`"
        | some r =>
          if !deeper then
            .error s!"line {ln}: `alloc` has an empty body — a scope holding nothing allocates nothing"
          else
          match readBlockAt f cInd C
                  (noteTabs ln [r.lo, r.hi]
                    { st with live := st.live ++ [r],
                              obs := st.obs ++ [obRange ln st.binders "anc" r],
                              aExt := st.aExt ++ [⟨ln, st.binders, r.hi⟩] })
                  rest [] with
          | .error e => .error e
          | .ok (body, st', rest') =>
            if body.isEmpty then .error s!"line {ln}: `alloc` has an empty body" else
            readBlockAt f ind C { st' with live := st.live } rest'
              (seqAll ([QECProg.stmt (QECStmt.alloc (ancRegionE r))] ++ body
                        ++ [QECProg.stmt QECStmt.free]) :: acc)
      -- Scoped `request` — the corridor is handed back by the closer, not by a written `release`.
      else if l.startsWith "request " && l.endsWith ":" then
        match parseRouteE ((l.drop 8).toString.dropEnd 1).copy with
        | none => .error s!"line {ln}: expected `request anc[lo,hi):` or `request route[r,c0,w):`"
        | some g =>
          if !deeper then .error s!"line {ln}: `request` has an empty body" else
          match readBlockAt f cInd C st rest [] with
          | .error e => .error e
          | .ok (body, st', rest') =>
            if body.isEmpty then .error s!"line {ln}: `request` has an empty body" else
            readBlockAt f ind C st' rest'
              (seqAll ([QECProg.stmt (QECStmt.request g)] ++ body
                        ++ [QECProg.stmt QECStmt.release]) :: acc)
      -- `when` before `merge`: a `condMerge` line contains the word `merge` too.
      else if (l.splitOn " = when ").length == 2 && l.endsWith ":" then
        match (l.dropEnd 1).copy.splitOn " with " with
        | [lhs, ancS] =>
          match lhs.splitOn " = when " with
          | [decl, sel0] =>
            match wsTop decl with
            | [tyS, nmS] =>
              match sel0.trimAscii.copy.splitOn "] merge " with
              | [selS, tgts] =>
                if !selS.trimAscii.copy.startsWith "parity[" then
                  .error s!"line {ln}: expected `when parity[c[e], …] merge <F> : <F>`"
                else
                match tgts.splitOn " : " with
                | [tS, eS] =>
                  match ((splitTop ',' ((selS.trimAscii.copy.drop 7).toString)).filter
                            (fun x => !x.isEmpty)).mapM parseCSlot,
                        parseFactorsE tS, parseFactorsE eS,
                        parseRangeE "anc" ancS, mergedTy C.types tyS with
                  | some sel, some fT, some fE, some ar, .ok dp =>
                    if fT.isEmpty || fE.isEmpty then
                      .error s!"line {ln}: a `when … merge` branch measures nothing"
                    else if !deeper then
                      .error s!"line {ln}: `{nmS.trimAscii.copy}` has an empty body — a seam that closes immediately measures nothing"
                    else
                    let addrs := (fT ++ fE).map Prod.snd
                    let st0 := noteTabs ln ([ar.lo, ar.hi] ++ sel
                                   ++ addrs.flatMap (fun a => [a.block, a.logical]))
                      { st with
                        merges := st.merges ++ [⟨nmS.trimAscii.copy, addrs⟩],
                        obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                          obCovered ln st.binders st.live "`when … merge`" ar,
                                          obMergedN ln st.binders dp.2.1 addrs,
                                      -- One pseudo-target on purpose: a conditional merge
                                      --   measures one branch, never both, so t = 1; but `tot`
                                      --   must still see every patch either branch joins, hence
                                      --   `fT ++ fE` and not `[fT]`.  `[fT, fE]` would silently
                                      --   make t = 2 for every conditional merge.
                                      obMergedK ln st.binders dp.2.2 [fT ++ fE]]
                                ++ addrs.map (fun a => obAddr ln st.binders "`when … merge`" a) }
                    match readBlockAt f cInd C st0 rest [] with
                    | .error e => .error e
                    | .ok (body, st', rest') =>
                      if body.isEmpty then .error
                        s!"line {ln}: `{nmS.trimAscii.copy}` has an empty body" else
                      readBlockAt f ind C { st' with merges := st.merges } rest'
                        (seqAll ([QECProg.stmt
                                    (QECStmt.condMerge sel (targetAt C.bases fT)
                                    (targetAt C.bases fE))]
                                  ++ body ++ [QECProg.stmt QECStmt.split]) :: acc)
                  | _, _, _, _, _ =>
                    .error s!"line {ln}: expected `<code>[[n,k,d]] T = when parity[c[e]] merge <F> : <F> with anc[lo,hi):`"
                | _ => .error s!"line {ln}: expected two branches, `<F> : <F>`, in a `when … merge`"
              | _ => .error s!"line {ln}: expected `when parity[c[e], …] merge …`"
            | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = when …`"
          | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = when …`"
        | _ => .error s!"line {ln}: expected `… with anc[lo,hi):`"
      else if (l.splitOn " = mergeBatch ").length == 2 && l.endsWith ":" then
        match (l.dropEnd 1).copy.splitOn " with " with
        | [lhs, ancS] =>
          match lhs.splitOn " = mergeBatch " with
          | [decl, tgtsS] =>
            match wsTop decl with
            | [tyS, nmS] =>
              match (tgtsS.splitOn " & ").mapM parseFactorsE,
                    parseRangeE "anc" ancS, mergedTy C.types tyS with
              | some tgts, some ar, .ok dp =>
                if tgts.any List.isEmpty || tgts.isEmpty then
                  .error s!"line {ln}: a `mergeBatch` target measures nothing"
                else if !deeper then
                  .error s!"line {ln}: `{nmS.trimAscii.copy}` has an empty body"
                -- §0b gate, which this production was missing.  `merge` applies `unknownReg`
                --   (below); the batch applied it to nothing, so a batch could name a register the
                --   unit does not declare and `patchAt` would default it to base 0.
                else match unknownReg C.bases "`mergeBatch`" (tgts.flatMap id) with
                | some e => .error s!"line {ln}: {e}"
                | none =>
                let addrs := (tgts.flatMap id).map Prod.snd
                let st0 := noteTabs ln ([ar.lo, ar.hi]
                               ++ addrs.flatMap (fun a => [a.block, a.logical]))
                  { st with
                    merges := st.merges ++ [⟨nmS.trimAscii.copy, addrs⟩],
                    obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                      obCovered ln st.binders st.live "`mergeBatch`" ar,
                                      obMergedN ln st.binders dp.2.1 addrs,
                                      -- The partition, not `addrs`: `t = tgts.length` is the
                                      --   seam's width and `addrs` cannot see it.
                                      obMergedK ln st.binders dp.2.2 tgts]
                            ++ addrs.map (fun a => obAddr ln st.binders "`mergeBatch`" a)
                            -- Order is deliberate — C11/C12 come after the `obAddr` list.
                            --   `runObligs`/`firstSome` reports the first failing obligation, and
                            --   `targetSupport` will happily key a block index past `count`, so an
                            --   out-of-range block must be reported as a range error and not as a
                            --   disjointness failure.
                            ++ [obBatchDisjoint ln st.binders C.fams tgts,
                                obBatchIndep    ln st.binders tgts] }
                match readBlockAt f cInd C st0 rest [] with
                | .error e => .error e
                | .ok (body, st', rest') =>
                  if body.isEmpty then .error
                    s!"line {ln}: `{nmS.trimAscii.copy}` has an empty body" else
                  readBlockAt f ind C { st' with merges := st.merges } rest'
                    (seqAll ([QECProg.stmt (QECStmt.mergeBatch (tgts.map (targetAt C.bases)))]
                              ++ body ++ [QECProg.stmt QECStmt.split]) :: acc)
              | _, _, _ =>
                .error s!"line {ln}: expected `<code>[[n,k,d]] T = mergeBatch <F> & <F> with anc[lo,hi):`"
            | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = mergeBatch …`"
          | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = mergeBatch …`"
        | _ => .error s!"line {ln}: expected `… with anc[lo,hi):`"
      else if (l.splitOn " = merge ").length == 2 && l.endsWith ":" then
        match (l.dropEnd 1).copy.splitOn " with " with
        | [lhs, ancS] =>
          match lhs.splitOn " = merge " with
          | [decl, facS] =>
            match wsTop decl with
            | [tyS, nmS] =>
              match parseFactorsE facS, parseRangeE "anc" ancS, mergedTy C.types tyS with
              | some fac, some ar, .ok dp =>
                if fac.isEmpty then .error s!"line {ln}: `merge` measures nothing"
                -- §0b enforcement: a unit addresses only the registers its signature declares.
                else match unknownReg C.bases "`merge`" fac with
                | some e => .error s!"line {ln}: {e}"
                | none =>
                if !deeper then
                  .error s!"line {ln}: `{nmS.trimAscii.copy}` has an empty body — a seam that closes immediately measures nothing"
                else
                let addrs := fac.map Prod.snd
                let st0 := noteTabs ln ([ar.lo, ar.hi]
                               ++ addrs.flatMap (fun a => [a.block, a.logical]))
                  { st with
                    merges := st.merges ++ [⟨nmS.trimAscii.copy, addrs⟩],
                    obs := st.obs ++ [obRange ln st.binders "anc" ar,
                                      obCovered ln st.binders st.live "`merge`" ar,
                                      obMergedN ln st.binders dp.2.1 addrs,
                                      -- One product, so `t = 1` — today's rule, unchanged.
                                      obMergedK ln st.binders dp.2.2 [fac]]
                            ++ addrs.map (fun a => obAddr ln st.binders "`merge`" a) }
                match readBlockAt f cInd C st0 rest [] with
                | .error e => .error e
                | .ok (body, st', rest') =>
                  if body.isEmpty then .error
                    s!"line {ln}: `{nmS.trimAscii.copy}` has an empty body" else
                  readBlockAt f ind C { st' with merges := st.merges } rest'
                    (seqAll ([QECProg.stmt (QECStmt.mergeOp (targetAt C.bases fac)
                                 (some ⟨dp.1, nmS.trimAscii.copy, dp.2.1, dp.2.2, ⟨ar.lo, ar.hi⟩⟩))]
                              ++ body ++ [QECProg.stmt QECStmt.split]) :: acc)
              | _, _, _ =>
                .error s!"line {ln}: expected `<code>[[n,k,d]] T = merge <factors> with anc[lo,hi):`"
            | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = merge …`"
          | _ => .error s!"line {ln}: expected `<code>[[n,k,d]] <name> = merge …`"
        | _ => .error s!"line {ln}: expected `… with anc[lo,hi):`"
      else
        match readStmt C st ln l with
        | .error e => .error e
        | .ok (p, st') => readBlockAt f ind C st' rest (p :: acc)

end FormalRV.QParamQEC.File
