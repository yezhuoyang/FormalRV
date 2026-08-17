/-
  FormalRV.Audit.CainXu2026.CainXuPPMSym
  ══════════════════════════════════════
  **THE PARAMETRIC LAYERED PPM SYNTAX — `LSym` — AND CAIN–XU'S PROTOCOL WRITTEN IN IT.**

  ## Why a new syntax was necessary, and why it lives here

  Two existing parametric routes both fail for this:

  * `Descent.PPMSym` (`Circ → Option PPMSym`) keeps loops as loops, but its leaves are `GateS` and
    it elaborates through ROTATIONS — it has no notion of a layer.  It also returns `none` on `H`,
    `Rz`, `measure`, `cif`, `ctrl`, so it refuses the full Shor program outright.
  * `PPM.Prog.LStmt`/`LProg` has layers, but its positions are `Nat` and its widths are list
    lengths — a layer of symbolic width is not expressible.

  So a layer whose WIDTH is a parameter had no representation: `toffoliLayerLProg` takes
  `List (Nat × Nat × Nat)`, whose length is fixed the moment it is written.

  `LSym` adds exactly that: a Toffoli layer given by a loop over a symbolic range, with every
  position a `GExpr`.

  ⚠ **WHY IT IS IN `Audit/` AND NOT IN `PPM/Syntax/`.**  `GExpr` lives in `Shor/Program/GateLang`.
  `PPM/Syntax/` is a leaf and must not depend on the program layer; `Shor/Program/` is the frozen
  layer and may import only itself, `Core/*` and Mathlib (`check_layering` R8); `Descent/` carries
  `PPMSym` and is explicitly not editable (`PPM/Syntax/Layered.lean` header).  The only place that
  may see both is the audit layer.  Recorded rather than worked around.

  ## What is closed

  One symbolic object, elaborated at ANY width, with no circuit instantiation:

      qclaSeedSym : LSym          -- the QCLA adder's seed layer, width `n` SYMBOLIC
      LSym.elab env aenv          -- → LProg at whatever `n` the environment says

  §4 checks that a symbolic-width layer elaborates to the paper's three layers of width `3n` and
  `n` magic requests at every `n` measured, and §5 that it agrees statement-for-statement with the
  concrete route on the same input — so the parametric and ground routes are one object, not two.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.CainXuPPMProtocol

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.CainXuPPMSym

open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.CainXuPPMProtocol

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. The syntax. -/

/-- **PARAMETRIC LAYERED PPM.**  The layered IR with `GExpr` positions and symbolic loop bounds.

    `toffLayer` is the constructor the concrete IR could not express: a Toffoli LAYER whose WIDTH
    is a parameter.  It denotes `hi − lo` Toffolis, the `v`-th acting on `(a, b, c)` with `v` bound
    to the index — so `a`, `b`, `c` are expressions in `v`, and the layer's width is `hi − lo`,
    itself an expression in the program's parameters.

    `magicBase`, `ancBase` and `slot0` are `GExpr` too, so a layer inside a `forRange` can advance
    its registers and its classical slots by mentioning the enclosing loop variable — which is what
    makes composition across a symbolic number of layers possible. -/
inductive LSym where
  | skip
  | toffLayer (magicBase ancBase slot0 : GExpr) (v : String) (lo hi : GExpr) (a b c : GExpr)
  | frameS (qs : List GExpr)
  | app (x y : LSym)
  | forRange (v : String) (lo hi : GExpr) (body : LSym)
  deriving Repr

/-- **THE ELABORATOR.**  Evaluate the parameters, unroll the loops, and hand each layer to the
    protocol of `CainXuPPMProtocol` — so the parametric route reuses the concrete lowering rather
    than re-implementing it. -/
def LSym.elab (aenv : ArrEnv) : VarEnv → LSym → LProg
  | _,   .skip => []
  | env, .toffLayer mb ab s0 v lo hi a b c =>
      let l := lo.eval env aenv
      let tofs : List (Nat × Nat × Nat) :=
        (List.range (hi.eval env aenv - l)).map fun k =>
          let e := (v, l + k) :: env
          (a.eval e aenv, b.eval e aenv, c.eval e aenv)
      toffoliLayerLProg (mb.eval env aenv) (ab.eval env aenv) (s0.eval env aenv) tofs
  | env, .frameS qs =>
      let pr := frameOn (qs.map fun q => q.eval env aenv)
      if pr.isEmpty then [] else [LStmt.seqStmt (.frame pr)]
  | env, .app x y => LSym.elab aenv env x ++ LSym.elab aenv env y
  | env, .forRange v lo hi body =>
      let l := lo.eval env aenv
      (List.range (hi.eval env aenv - l)).foldl
        (fun acc k => acc ++ LSym.elab aenv ((v, l + k) :: env) body) []

/-! ## §2. Cain–Xu's protocol, written parametrically. -/

private def v' (s : String) : GExpr := .var s
private def n' (k : Nat) : GExpr := .lit k

/-- **THE QCLA ADDER'S SEED LAYER, PARAMETRICALLY.**  `Z[i+1] ^= A[i] ∧ B[i]` for `i < n` — `n`
    Toffolis on pairwise disjoint triples, hence ONE Toffoli layer, hence three PPM layers of
    width `3n`.  The width is the parameter `n`; nothing here is instantiated. -/
def qclaSeedSym : LSym :=
  .toffLayer (v' "mb") (v' "ab") (n' 0) "i" (n' 0) (v' "n")
    (.add (v' "qa") (v' "i"))
    (.add (v' "qb") (v' "i"))
    (.add (.add (v' "qz") (v' "i")) (n' 1))

/-- A symbolic NUMBER of seed layers, registers and slots advancing per layer — the shape a whole
    modexp fold has.  `m` layers of `n` Toffolis each, all parametric. -/
def qclaSeedFoldSym : LSym :=
  .forRange "j" (n' 0) (v' "m")
    (.toffLayer
      (.add (v' "mb") (.mul (.mul (n' 3) (v' "n")) (v' "j")))
      (.add (v' "ab") (.mul (.mul (n' 3) (v' "n")) (v' "j")))
      (.mul (.mul (n' 9) (v' "n")) (v' "j"))
      "i" (n' 0) (v' "n")
      (.add (v' "qa") (v' "i"))
      (.add (v' "qb") (v' "i"))
      (.add (.add (v' "qz") (v' "i")) (n' 1)))

/-- The environment a QCLA-shaped lowering needs. -/
def envAt (n m : Nat) : VarEnv :=
  [("n", n), ("m", m), ("qa", 0), ("qb", n), ("qz", 2 * n),
   ("mb", 1000000), ("ab", 2000000)]

/-! ## §3. ONE OBJECT, ANY WIDTH. -/

-- ★★★★★ **A SYMBOLIC-WIDTH LAYER ELABORATES TO THE PAPER'S SHAPE AT EVERY `n`.**  Three timed
--       layers of width `3n`, `n` `useCCZ` requests, `9n` frame statements — from ONE `LSym`,
--       with no circuit instantiated and no `n` baked in.
#guard
  ([1, 2, 4, 8, 16, 64] : List Nat).all fun n =>
    let lp := LSym.elab [] (envAt n 1) qclaSeedSym
    rep s!"parametric seed layer n={n}: timed={timedLayers lp} magic={magicRequests lp} wf={LProg.wf lp}"
      (LProg.wf lp
        && timedLayers lp == 3
        && magicRequests lp == n
        && (lp.filter fun st => match st with
              | .parMeasure _ _ => true | .parMeasureSel _ _ => true | _ => false).all
             (fun st => LStmt.layerWidth st == 3 * n))

-- ★★★★ AND AT RSA-2048's RUNWAY-PIECE WIDTH, from the same object — the point of a parametric
--      syntax is that this costs nothing extra.
#guard
  let lp := LSym.elab [] (envAt 1060 1) qclaSeedSym
  rep s!"parametric at n=1060: timed={timedLayers lp} magic={magicRequests lp}"
    (timedLayers lp == 3 && magicRequests lp == 1060 && LProg.wf lp)

-- ★★★★ **AND A SYMBOLIC NUMBER OF LAYERS.**  `m` layers of `n` Toffolis: `3m` timed layers and
--      `m·n` magic requests, with registers and classical slots advancing per layer — so the fold
--      composes without the slot counter being threaded by hand at elaboration time.
#guard
  ([(2,3), (4,5), (8,2), (16,4)] : List (Nat × Nat)).all fun (n, m) =>
    let lp := LSym.elab [] (envAt n m) qclaSeedFoldSym
    rep s!"parametric fold n={n} m={m}: timed={timedLayers lp} magic={magicRequests lp}"
      (LProg.wf lp && timedLayers lp == 3 * m && magicRequests lp == n * m)

/-! ## §4. THE PARAMETRIC AND GROUND ROUTES ARE ONE OBJECT. -/

-- ★★★★★ **THE COMMUTING SQUARE.**  Elaborating the symbolic layer equals applying the concrete
--       protocol to the same triples — statement for statement, not merely in shape.  Without this
--       the parametric route would be a second implementation that could drift from the first.
#guard
  ([1, 2, 4, 8, 16] : List Nat).all fun n =>
    let sym := LSym.elab [] (envAt n 1) qclaSeedSym
    let grd := toffoliLayerLProg 1000000 2000000 0
                 ((List.range n).map fun i => (0 + i, n + i, 2 * n + i + 1))
    rep s!"parametric = ground at n={n}: {sym.length} vs {grd.length}"
      (sym == grd)

-- ★ NON-VACUITY: the elaborated program is not empty and really does scale with `n`.
#guard
  rep s!"non-vacuity: n=4 → {(LSym.elab [] (envAt 4 1) qclaSeedSym).length}, n=8 → {(LSym.elab [] (envAt 8 1) qclaSeedSym).length}"
    ((LSym.elab [] (envAt 4 1) qclaSeedSym).length != 0
      && (LSym.elab [] (envAt 8 1) qclaSeedSym).length
           > (LSym.elab [] (envAt 4 1) qclaSeedSym).length)

end FormalRV.Audit.CainXu2026.CainXuPPMSym
