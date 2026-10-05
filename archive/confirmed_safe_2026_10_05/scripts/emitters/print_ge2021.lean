/-
  scripts/emitters/print_ge2021.lean — a gadget-level pretty-print of the GE2021 program.

  NOT lossless.  Two arms of the shipped renderer are repaired here (below); THREE
  ambiguities remain and are listed under "Residual".  An adversarial check of an
  earlier draft of this header found a live counterexample inside the output, so
  the word "lossless" is deliberately absent.

  Run:  LEAN_NUM_THREADS=2 lake env lean scripts/emitters/print_ge2021.lean
  Out:  docs/GE2021_PROGRAM.pp.txt   (UTF-8, written with IO.FS.writeFile)

  Why this exists and how it differs from `scripts/emitters/EmitGidneyPrograms.lean`
  ------------------------------------------------------------------------
  `EmitGidneyPrograms.lean` renders with the SHIPPED `Circ.renderG`
  (FormalRV/Shor/Program/GateLang.lean:492).  That renderer is LOSSY in two ways:

    * `Circ.forRange` and `Circ.forRangeH` print the SAME line
      (GateLang.lean:330-338 vs :336-338).  They are different constructors with
      different `Gate` translations — `forRange` accumulates
      `((I ; c₀) ; c₁) ; …` (GateLang.lean:300-302, docstring :177-179), `forRangeH`
      is head-first `c₀ ; (c₁ ; (… ; I))` (GateLang.lean:303-305, docstring :180-182).
      A reader of the shipped dump cannot tell which loop shape a `for` line is.
    * `Circ.skip` prints NOTHING (GateLang.lean:312 / :493), so `seq a skip`
      and `a` are indistinguishable, and a gadget whose whole body is `skip`
      prints as an empty declaration.

  `renderX` below is `Circ.renderG` with EXACTLY those two arms changed; every
  other arm is byte-identical to the shipped one, Unicode included.  `renderX`
  closes over `GE2021Paper.env` (the script is GE2021-specific), which is what
  lets it keep the required `String → Circ → List String` signature while still
  rendering `call`s at gadget level with their parameter names.

  Residual (honest) ambiguities of `renderX`, i.e. things it still cannot show:
    * **EXPRESSION ASSOCIATION.**  `renderX` delegates every index expression to the
      shipped `GExpr.pretty` (GateLang.lean:71-85), which prints both children of
      `.add`/`.sub` at `paren = false` (:76-77).  So `add (sub A t) 1` and
      `sub A (add t 1)` both emit `A-t+1`, and under truncated ℕ subtraction
      (GateLang.lean:60) they are DIFFERENT functions.  Two live instances in the
      output, both real gadget arguments, not hypotheticals:
        - `Rz(expWire+i, -π/2^m·wExp+i-t+1)` — source GE2021Paper.lean:403 is
          `add (sub (add (mul m wExp) i) t) 1` = ((m·wExp+i)−t)+1;
          at m=i=t=0 that is 1, while the other reading gives 0.
        - `if bit W-1-j of T[tOff+base]` — source GidneyPrograms.lean:176 is
          `sub (sub W 1) j` = (W−1)−j; the other reading is W−(1−j), which differs
          for every j ≥ 1.
      `GExpr.prettyP` additionally DROPS a literal-0 operand of `.add` (:74-75),
      by its own comment "display-only".
    * `Circ.seq` is FLATTENED (inherited from the shipped renderer, GateLang.lean:329),
      so `seq a (seq b c)` and `seq (seq a b) c` print identically.  Not fixed here
      because the task pinned every non-`forRange`/non-`skip` arm to be byte-identical.
      Note this is exactly the distinction `forRange`/`forRangeH` encode, which is
      why those two ARE disambiguated.
    * `Circ.prim n args` and a `Circ.call n args` to a gadget NOT in `env` would
      print identically.  Moot here: `grep -n 'Circ.prim\|\.prim \|prim "'` over
      GidneyPrograms.lean and GE2021Paper.lean returns nothing, and the STATS block
      reports the count of unresolved call names (0 means the case cannot arise).
-/
import FormalRV.Shor.Program.GE2021Paper

open FormalRV.Shor.Program.GateLang

/-- The GE2021 gadget environment: `ge2021Gadgets ++ gidneyGadgets`
    (FormalRV/Shor/Program/GE2021Paper.lean:440). -/
def geEnv : GadgetEnv := FormalRV.Shor.Program.GE2021Paper.env

/-! ## §1. The renderer — the shipped one with two arms repaired (still not lossless) -/

/-- **`Circ.renderG` (GateLang.lean:492) with the two lossy arms repaired.**

    Changed, and only these:
      * `.skip` now prints `skip` instead of nothing.
      * `.forRange` / `.forRangeH` carry a shape tag naming the `Gate`-translation
        association they produce, so the two constructors never print the same line.
    Everything else is byte-for-byte the shipped renderer (`genv` replaced by the
    fixed `geEnv`, so calls still render at gadget level with parameter names). -/
def renderX (ind : String) : Circ → List String
  | .skip        => [ind ++ "skip"]
  | .X q         => [ind ++ "X(" ++ q.pretty ++ ")"]
  | .CX a b      => [ind ++ "CX(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
  | .CCX a b c   => [ind ++ "CCX(" ++ a.pretty ++ ", " ++ b.pretty ++ ", " ++ c.pretty ++ ")"]
  | .H q         => [ind ++ "H(" ++ q.pretty ++ ")"]
  | .Rz q k      => [ind ++ "Rz(" ++ q.pretty ++ ", -π/2^" ++ k.pretty ++ ")"]
  | .measure q c => [ind ++ "measure(" ++ q.pretty ++ ") → c[" ++ c.pretty ++ "]"]
  | .cif c b     => (ind ++ "if c[" ++ c.pretty ++ "]:") :: renderX (ind ++ "  ") b
  | .inv b       => (ind ++ "reverse:") :: renderX (ind ++ "  ") b
  | .prim n args => [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"]
  | .call n args =>
      let shown := match geEnv.find n with
        | some d => String.intercalate ", "
            ((d.params.zip args).map (fun pa => pa.1 ++ "=" ++ pa.2.pretty))
        | none   => String.intercalate ", " (args.map GExpr.pretty)
      [ind ++ n ++ "(" ++ shown ++ ")"]
  | .ctrl c b      => (ind ++ "controlled by qubit " ++ c.pretty ++ ":") :: renderX (ind ++ "  ") b
  | .embed o b     => (ind ++ "at offset " ++ o.pretty ++ ":") :: renderX (ind ++ "  ") b
  | .ite p a .skip => (ind ++ "if " ++ p.pretty ++ ":") :: renderX (ind ++ "  ") a
  | .ite p .skip b => (ind ++ "unless " ++ p.pretty ++ ":") :: renderX (ind ++ "  ") b
  | .ite p a b     => ((ind ++ "if " ++ p.pretty ++ ":") :: renderX (ind ++ "  ") a)
                        ++ ((ind ++ "else:") :: renderX (ind ++ "  ") b)
  | .seq a b       => renderX ind a ++ renderX ind b
  | .forRangeH v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do"
           ++ "    ‹forRangeH — HEAD-FIRST: c₀ ; (c₁ ; (… ; I))›")
        :: renderX (ind ++ "  ") b
  | .forRangeDown v hi b =>
      (ind ++ "for " ++ v ++ " = " ++ hi.pretty ++ "-1 down to 0 do")
        :: renderX (ind ++ "  ") b
  | .forRange v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do"
           ++ "    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›")
        :: renderX (ind ++ "  ") b

/-! ## §2. The call graph -/

/-- Every `Circ.call` name occurring in a circuit, recursing through every structural
    constructor (`cif`, `ctrl`, `embed`, `ite`, `seq`, `forRange`, `forRangeH`,
    `forRangeDown`, `inv`).  Duplicates are kept; the walk in §3 dedups. -/
def callNames : Circ → List String
  | .call n _           => [n]
  | .cif _ b            => callNames b
  | .ctrl _ b           => callNames b
  | .embed _ b          => callNames b
  | .inv b              => callNames b
  | .ite _ a b          => callNames a ++ callNames b
  | .seq a b            => callNames a ++ callNames b
  | .forRange _ _ _ b   => callNames b
  | .forRangeH _ _ _ b  => callNames b
  | .forRangeDown _ _ b => callNames b
  | _                   => []

/-! ## §3. Transitive closure in DEPENDENCY ORDER -/

/-- DFS state.  `visited` is the cycle-breaker — `unaryQROMSeg` (GidneyPrograms.lean:149)
    CALLS ITSELF (:158, :164), so a name is marked visited BEFORE its callees are
    walked; without that the walk does not terminate. -/
structure Walk where
  visited : List String := []
  /-- post-order: a gadget is appended only after all of its callees. -/
  order   : List String := []
  /-- called but not defined in `geEnv`. -/
  missing : List String := []

/-- Post-order DFS.  `fuel` bounds the recursion depth (belt and braces: the
    `visited` check already makes the depth ≤ `geEnv.length`, but the fuel means
    this is a plain structural recursion, not a `partial def`). -/
def dfs : Nat → Walk → String → Walk
  | 0,      st, _ => st
  | fuel+1, st, n =>
      if st.visited.contains n then st
      else match geEnv.find n with
        | none   => { st with visited := n :: st.visited, missing := st.missing ++ [n] }
        | some d =>
            let st1 : Walk := { st with visited := n :: st.visited }
            let st2 := (callNames d.body).foldl (fun s m => dfs fuel s m) st1
            { st2 with order := st2.order ++ [n] }

/-- Reachable gadgets of `c`, callees before callers, each exactly once. -/
def walkFrom (c : Circ) : Walk :=
  (callNames c).foldl (fun s m => dfs 4096 s m) {}

/-- Indices at which the dependency order is violated: a gadget that calls a
    gadget appearing LATER in the list (self-calls excluded — a self-recursive
    gadget cannot precede itself). -/
def orderViolations (order : List String) : List String :=
  let pos : String → Nat := fun n => order.findIdx (fun m => m == n)
  order.foldl (fun acc n =>
    match geEnv.find n with
    | none   => acc
    | some d =>
        let bad := (callNames d.body).filter (fun m =>
          m != n && order.contains m && pos m > pos n)
        if bad.isEmpty then acc
        else acc ++ [n ++ " → " ++ String.intercalate "," bad.eraseDups]) []

/-! ## §4. Output assembly -/

def bar : String := String.ofList (List.replicate 92 '=')
def dash : String := String.ofList (List.replicate 92 '-')

/-! ### Renderer self-test — the losslessness claim, DEMONSTRATED

The two repairs must be exhibited, not asserted.  Note that neither fires in the
GE2021 program itself: every `Circ.skip` reachable from `ge2021FullShor` sits in an
`ite` ELSE branch, which the shipped `.ite p a .skip` arm already renders
unambiguously (as `if p:` with no `else:`), so the `.skip` arm is unexercised there.
These fixtures exercise both. -/

def fixSeqSkip : Circ := Circ.seq (Circ.X (GExpr.lit 0)) Circ.skip
def fixBare    : Circ := Circ.X (GExpr.lit 0)
def fixFR      : Circ := Circ.forRange  "k" (GExpr.lit 0) (GExpr.lit 2) (Circ.X (GExpr.var "k"))
def fixFRH     : Circ := Circ.forRangeH "k" (GExpr.lit 0) (GExpr.lit 2) (Circ.X (GExpr.var "k"))

/-- Node count of a `Circ` AST (used only as evidence that the instantiated program
    really was forced). -/
def nodeCount : Circ → Nat
  | .cif _ b            => 1 + nodeCount b
  | .ctrl _ b           => 1 + nodeCount b
  | .embed _ b          => 1 + nodeCount b
  | .inv b              => 1 + nodeCount b
  | .ite _ a b          => 1 + nodeCount a + nodeCount b
  | .seq a b            => 1 + nodeCount a + nodeCount b
  | .forRange _ _ _ b   => 1 + nodeCount b
  | .forRangeH _ _ _ b  => 1 + nodeCount b
  | .forRangeDown _ _ b => 1 + nodeCount b
  | _                   => 1

def renderDecl (n : String) : List String :=
  match geEnv.find n with
  | none   => ["gadget " ++ n ++ "   -- ****NOT FOUND IN env****"]
  | some d =>
      ("gadget " ++ d.name ++ "(" ++ String.intercalate ", " d.params ++ ")"
        ++ (if d.doc == "" then "" else "   -- " ++ d.doc))
        :: renderX "  " d.body

def top : Circ := FormalRV.Shor.Program.GE2021Paper.ge2021FullShor

def buildBody : List String :=
  let w := walkFrom top
  let names := w.order
  let unreached := (geEnv.map (·.name)).filter (fun n => !names.contains n)
  -- A. header
  [ bar
  , "GE2021 (arXiv:1905.09749) — FormalRV.Shor.Program.GE2021Paper.ge2021FullShor"
  , "reachable gadgets: " ++ toString names.length
  , bar
  , "Generated by scripts/emitters/print_ge2021.lean — do not hand-edit."
  , "Renderer: script-local `renderX`, = the shipped `Circ.renderG`"
  , "(FormalRV/Shor/Program/GateLang.lean:492) with TWO arms repaired:"
  , "  * `skip` prints `skip` (shipped: prints nothing)."
  , "  * `forRange` / `forRangeH` carry a ‹…› shape tag (shipped: identical lines)."
  , "Every other arm is byte-identical to the shipped renderer."
  , "⚠ THIS RENDERING IS NOT LOSSLESS.  Three ambiguities remain; the printed text"
  , "  does NOT determine the AST.  Read the AST when it matters."
  , "  1. EXPRESSION ASSOCIATION.  `GExpr.pretty` parenthesises neither child of"
  , "     `.add`/`.sub` (GateLang.lean:76-77), so `(A-t)+1` and `A-(t+1)` both print"
  , "     `A-t+1` — and under truncated ℕ subtraction (:60) they differ.  Two live"
  , "     instances below, both real gadget arguments: the `Rz(expWire+i, …-t+1)` in"
  , "     `gExpWindowPrep` (source GE2021Paper.lean:403 = ((m·wExp+i)−t)+1) and the"
  , "     `bit W-1-j` guard in `unaryQROMSeg` (source GidneyPrograms.lean:176 ="
  , "     (W−1)−j).  `GExpr.prettyP` also DROPS a literal-0 `.add` operand (:74-75)."
  , "  2. `seq` is FLATTENED (GateLang.lean:329): seq-ASSOCIATION is not shown."
  , "  3. `prim n args` would print as `call n args` does.  Moot here: this program"
  , "     contains no `prim`, and the unresolved-call count in STATS below is 0."
  , "This is the GADGET-LEVEL program: loops stay rolled and gadget calls stay calls."
  , "The instantiated circuit (`ge2021FullShorInst`, GE2021Paper.lean:1220) is NOT"
  , "printed.  At `fullEnvG`'s toy parameters it is small (node count in STATS below);"
  , "at the paper's parameters (bits=2048, numMults=246, numWin=1024) it is"
  , "astronomically large, and only the rolled form above is readable at all."
  , ""
  , dash
  , "SECTION B — ge2021FullShor (top level)"
  , dash
  ]
  ++ renderX "" top
  ++ [ ""
     , dash
     , "SECTION C — the " ++ toString names.length ++ " reachable gadgets, DEPENDENCY ORDER"
     , "             (callees strictly before callers; each gadget exactly once)"
     , dash
     , ""
     , "order: " ++ String.intercalate ", " names
     , ""
     ]
  ++ (names.flatMap (fun n => renderDecl n ++ [""]))
  ++ [ dash
     , "SECTION D — the parameter environment `fullEnvG` (GE2021Paper.lean:1124)"
     , dash
     ]
  ++ (FormalRV.Shor.Program.GE2021Paper.fullEnvG.map
        (fun p => "  " ++ p.1 ++ " = " ++ toString p.2))
  ++ [ ""
     , "  (array parameters come from `GidneyPrograms.arrs`; `wellScoped` declares the"
     , "   single array symbol \"T\" — GE2021Paper.lean:1149)"
     , ""
     , dash
     , "SECTION E — STATS"
     , dash
     , "  reachable gadgets                  : " ++ toString names.length
     , "  total gadgets in env               : " ++ toString geEnv.length
     , "  gadgets in env NOT reachable       : " ++ toString unreached.length
     , "  called-but-undefined gadget names  : " ++ toString w.missing.length
         ++ (if w.missing.isEmpty then "" else "  " ++ String.intercalate "," w.missing)
     , "  dependency-order violations        : " ++ toString (orderViolations names).length
         ++ (if (orderViolations names).isEmpty then ""
             else "  " ++ String.intercalate " | " (orderViolations names))
     , "  ge2021FullShor.hasCall             : "
         ++ toString (Circ.hasCall top)
     , "  ge2021FullShor.noCall              : "
         ++ toString (Circ.noCall top)
     , "  ge2021FullShor AST nodes           : " ++ toString (nodeCount top)
     , ""
     , "  renderer self-test — the TWO repaired arms, measured not asserted:"
     , "    shipped renderG  `X(0) ⨾ skip`  vs  `X(0)`     collide : "
         ++ toString (Circ.renderG geEnv "" fixSeqSkip == Circ.renderG geEnv "" fixBare)
     , "    renderX          `X(0) ⨾ skip`  vs  `X(0)`     collide : "
         ++ toString (renderX "" fixSeqSkip == renderX "" fixBare)
     , "    shipped renderG  forRange vs forRangeH         collide : "
         ++ toString (Circ.renderG geEnv "" fixFR == Circ.renderG geEnv "" fixFRH)
     , "    renderX          forRange vs forRangeH         collide : "
         ++ toString (renderX "" fixFR == renderX "" fixFRH)
     , "    (each repair must read  shipped=true / renderX=false.  This exercises ONLY"
     , "     the two repaired arms; it cannot see the three residual ambiguities above.)"
     ]

/-- Line whose content is replaced in stage 2 (see `main`); its LINE COUNT is fixed,
    so the "total printed lines" figure below stays correct either way. -/
def instPlaceholder : String :=
  "  ge2021FullShorInst hasCall/noCall   : (stage 2 — not yet computed)"

/-- Stage-2 payload, forced EAGERLY so the elapsed time below measures it.  Lean's
    `let x := e` in a `do` block is a lazy thunk, so an earlier version timed nothing
    and reported 0 ms; building the string inside the timed region fixes that. -/
def instLineOf : String :=
  let inst := FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst
  s!"  ge2021FullShorInst hasCall/noCall   : {Circ.hasCall inst} / {Circ.noCall inst}"
    ++ s!", {nodeCount inst} AST nodes"

def instPlaceholder2 : String :=
  "  (ge2021FullShorInst = Circ.instantiate env arrs 60000 fullEnvG ge2021FullShor,"

def instPlaceholder3 : String :=
  "   GE2021Paper.lean:1220 — forcing it is the only expensive computation here)"

def outPath : String := "docs/GE2021_PROGRAM.pp.txt"

def assemble (instLine : String) : String :=
  let body := buildBody ++ [instLine, instPlaceholder2, instPlaceholder3]
  -- two further real lines follow (the total line itself, and the closing bar); the
  -- trailing "" only terminates the file with a newline, so it is not a line.
  let total := body.length + 2
  String.intercalate "\n"
    (body ++ [ "  total printed lines (this file)    : " ++ toString total
             , bar
             , "" ])

def main : IO Unit := do
  IO.FS.createDirAll "docs"
  -- Stage 1: everything that is cheap.  Written FIRST, so a hang in stage 2
  -- still leaves a complete file on disk.
  IO.FS.writeFile outPath (assemble instPlaceholder)
  IO.println s!"stage 1 written: {outPath}"
  -- Stage 2: the instantiated program.  `GE2021Paper`'s own #guards already force
  -- this object (GE2021Paper.lean:1279, :1290), so it is known to terminate at
  -- `fullEnvG`'s (small) parameters.
  let t0 ← IO.monoMsNow
  -- `IO.lazyPure` + a use of the result is what actually FORCES the thunk here.
  let line ← IO.lazyPure (fun _ => instLineOf)
  if line.length == 0 then IO.println "(unreachable)"
  let t1 ← IO.monoMsNow
  IO.FS.writeFile outPath (assemble (line ++ s!"   ({t1 - t0} ms)"))
  IO.println s!"stage 2 written: {line} in {t1 - t0} ms"

#eval main
