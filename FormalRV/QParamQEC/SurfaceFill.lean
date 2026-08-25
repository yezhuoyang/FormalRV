/-
  FormalRV.QParamQEC.SurfaceFill
  ──────────────────────────────
  **THE §1b SURFACE FIELDS, FILLED — which classical bits, which ancillas, which block.**

  **Owner, 2026-08-24:** *"there exist `extract rounds=3 / decode rounds=3` without specifying the
  set of classical bits storing the syndrome data.  Also `merge Z[Q[0][0]] X[Q[1][0]] …` is
  outdated, please use `mergedSurface T = merge … with anc[abase, abase+5)`."*

  `Kernel/Syntax.lean` §1b gave `mergeOp`/`extract`/`decode`/`magic` their surface fields, and the
  READER fills them from a parsed file.  The LOWERING did not — it emits `none` — so the compiler's
  output still printed the short forms, which the reader refuses.  This pass fills them.

  ## ★★ NOTHING HERE IS INVENTED — three of the four are RECOVERED, one is ASSIGNED

  | field | where it comes from |
  |---|---|
  | the merge's `anc[lo,hi)` | the ENCLOSING `alloc`, a sibling earlier in the same `seq` spine |
  | the extract's `T0[0][0]` | the seam that is OPEN at that point |
  | the merged block's `n` | Σ `CSSCode.n` over the operands — the same sum `obMergedN` CHECKS |
  | the syndrome band `c[lo,hi)` | **ASSIGNED**, by a counter, exactly as `AncBand` assigns ancilla |

  The block NAME (`T0`, `T1`, …) is a binding, and a binding's name is arbitrary by construction.

  ## The width is the reader's own formula, not a second one

  `File.obExtract` refuses unless `hi - lo = rounds × Σ checkCount`.  `cUsed` computes that same
  product from the same `checkCount`, so the band this pass assigns is the band the reader demands.
  A second formula here would be a number that agrees by luck.

  ## ⚠ `cUsed` MULTIPLIES over a loop, and `#` BINDERS RUN ONCE

  Identical to `AncBand`, for the identical reason: syndrome bits are single-assignment
  (`classical-bits-are-single-assignment`), so trip `i` writes bits earlier trips do not share; and
  `iteProg`/`callProg` build `forRange`s that run AT MOST ONCE, so multiplying by their bound would
  drag the GUARD into the total and leak a loop variable into a top-level header.

  No `sorry`, no `axiom`.
-/
import FormalRV.QParamQEC.AncBand
import FormalRV.QParamQEC.ResourceModel

namespace FormalRV.QParamQEC.SurfaceFill

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC
open FormalRV.QParamQEC.AncBand

/-! ## §1. How many syndrome bits a program writes. -/

/-- Checks on the patches a merge touches — `Σ checkCount`, the sum `File.obExtract` computes.
⚠ A patch whose family cannot be resolved contributes NOTHING and the caller must treat that as a
refusal, not as zero: a silently short band is a band the reader rejects for the wrong reason. -/
def mergeChecks (D : QecDecl) (t : LTarget) : Nat :=
  (t.map (fun f =>
    match D.families.head? with
    -- ★ ONE family is the emitter's layout (the naive sequential map), so a patch's code is that
    --   family's.  A multi-family file needs the patch index grounded, which is why this is stated
    --   rather than generalised on a guess.
    | some fam => FormalRV.QParamQEC.checkCount fam.code
    | none => 0)).foldl (· + ·) 0

/-- Syndrome bits one statement writes. -/
def cOfStmt (D : QecDecl) (openChecks : Nat) : QECStmt → IdxExpr
  | .extract r _ => mulN r (.lit openChecks)
  | _ => .lit 0

/-- One patch's checks — a single-patch read, not a merged block. -/
def oneChecks (D : QecDecl) : Nat :=
  match D.families.head? with
  | some fam => FormalRV.QParamQEC.checkCount fam.code
  | none => 0

/-- Bits a whole program writes.  ★ Loop-aware exactly as `AncBand.ancUsed` is. -/
def cUsed (D : QecDecl) (A : Appetite) : Nat → QECProg → IdxExpr
  | oc, .skip => .lit 0
  | oc, .stmt s => cOfStmt D oc s
  | oc, .seq a b => addN (cUsed D A oc a) (cUsed D A oc b)
  | oc, .forRange v lo hi b =>
      if v.startsWith "#" then cUsed D A oc b else mulN (subN hi lo) (cUsed D A oc b)
  | _, .call nm args =>
      match A.find? (fun g => g.1 == nm) with
      | none => .lit 0
      | some (_, formals, use) => subst (formals.zip args) use

/-! ## §2. The fill. -/

/-- What is in scope at a point in the `seq` spine. -/
structure St where
  /-- The band the enclosing `alloc` opened. -/
  anc   : Band := ⟨.lit 0, .lit 0⟩
  /-- The seam currently open: type, binding, check count, and the operators it merged — which are
  exactly what its `split` yields, the symmetry the owner asked for. -/
  seam  : Option (String × String × Nat × LTarget) := none
  /-- Next free syndrome bit. -/
  cbase : IdxExpr := .lit 0
  /-- Bands the last `extract` wrote — what `decode` must name. -/
  lastC : Band := ⟨.lit 0, .lit 0⟩
  /-- Counter for `T0`, `T1`, … -/
  n     : Nat := 0

/-- The merged type a `k`-operand merge binds, as the emitter names it in `codes:`. -/
def mergedTyName (k : Nat) : String := "merged" ++ toString k

/-- A band from a rebased ancilla region (`AncBand` has already made it `.rect 1 lo w`). -/
def bandOfRegion : RegionE → Band
  | .rect _ lo w => ⟨lo, addN lo w⟩
  | .cells cs => ⟨.lit 0, .lit cs.length⟩

/-- **HOW MANY SYNDROME BITS, AND THE SEAM AT THE END** — the same walk as `fill`, without
rebuilding the program.

⚠⚠ **`fill` CALLING ITSELF FOR THE PER-TRIP WIDTH WAS EXPONENTIAL.**  Its loop arm filled the body
ONCE at base 0 to measure it and again at the real base to emit it — so nesting depth `d` cost
`2^d` walks, and `30_MeasAdder` (2,143 gadget nodes, nested loops) stopped finishing at all.
★ This twin threads the identical state and returns only the count, so a loop costs ONE extra
linear pass instead of doubling.  It is not a second formula: every arm mirrors `fill`'s. -/
def usedOf (D : QecDecl) (A : Appetite) : St → QECProg → IdxExpr × St
  | st, .skip => (st.cbase, st)
  | st, .seq a b =>
      let (_, st1) := usedOf D A st a
      usedOf D A st1 b
  | st, .forRange v lo hi b =>
      -- ⚠⚠ **ONE PASS.**  This arm walked the body TWICE — once at base 0 to measure it, once at
      --   the real base to thread the state out — so `usedOf` was exponential in nesting depth,
      --   exactly the defect it was written to remove from `fill`.  Moving a doubling is not
      --   removing it, and `30_MeasAdder` stopped finishing a second time before I measured again.
      -- ★ The second pass was never needed: the walk at base 0 already yields BOTH the per-trip
      --   width and the seam/ancilla state the body ends in, and the total is `(hi-lo)*u` — the
      --   bases inside do not change which seam is open when the loop exits.
      let (_, st0) := usedOf D A { st with cbase := .lit 0 } b
      let u := st0.cbase
      let fin := if v.startsWith "#" then addN st.cbase u
                 else addN st.cbase (mulN (subN hi lo) u)
      (fin, { st0 with cbase := fin })
  | st, .call nm args =>
      let u := match A.find? (fun g => g.1 == nm) with
               | none => .lit 0
               | some (_, formals, use) => subst (formals.zip args) use
      let fin := addN st.cbase u
      (fin, { st with cbase := fin })
  | st, .stmt s =>
      match s with
      | .alloc r => (st.cbase, { st with anc := bandOfRegion r })
      | .mergeOp t none =>
          let ck := mergeChecks D t
          (st.cbase, { st with seam := some ("", "", ck, t), n := st.n + 1 })
      | .extract r none =>
          match st.seam with
          | none => (st.cbase, st)
          | some (_, _, ck, _) =>
              let hi := addN st.cbase (mulN r (.lit ck))
              (hi, { st with cbase := hi })
      | .extract r (some _) =>
          let hi := addN st.cbase (mulN r (.lit (oneChecks D)))
          (hi, { st with cbase := hi })
      | .split _ => (st.cbase, { st with seam := none })
      | _ => (st.cbase, st)

/-- **FILL.**  Walks the spine left to right, which is execution order, threading `St`. -/
def fill (D : QecDecl) (A : Appetite) : St → QECProg → QECProg × St
  | st, .skip => (.skip, st)
  | st, .seq a b =>
      let (a', st1) := fill D A st a
      let (b', st2) := fill D A st1 b
      (.seq a' b', st2)
  | st, .forRange v lo hi b =>
      -- ★ Trip `v` starts `(v - lo)` bodies in — the same shape `AncBand.rebase` uses, and `#`
      --   binders run once so they do not advance.
      -- ★★ THE PER-TRIP USAGE IS MEASURED BY FILLING THE BODY, not by `cUsed`.
      --   ⚠⚠ `cUsed` takes an `openChecks` argument that EVERY caller passed as `0`, because the
      --   check count of an `extract` depends on the seam OPEN at that point — which is state, and
      --   a pure function over the subtree cannot see it.  So `cUsed` returned 0 for every extract,
      --   loops advanced by 0, and `10_DJ` declared `c: 216` while its own bands reached 456.
      --   ★ Filling the body at base 0 gives the exact per-trip width from the walk that DOES
      --     track the seam — one definition, not a second formula that could disagree.
      let u := (usedOf D A { st with cbase := .lit 0 } b).1
      let base := if v.startsWith "#" then st.cbase
                  else addN st.cbase (mulN (subN (.var v) lo) u)
      let (b', st') := fill D A { st with cbase := base } b
      -- ⚠⚠ **ADVANCE PAST THE LOOP, DO NOT RESTORE.**  This arm used to hand back `st.cbase` —
      --   the base from BEFORE the loop — so every statement after a loop re-used the bits the
      --   loop had just written, and the running total finished far short of the body: `10_DJ`
      --   declared `c: 216` while its own emitted bands reached **432**.
      --   ★ `AncBand.rebase` never had this bug because it is not stateful: it recomputes each
      --     base from `ancUsed`, so a `seq` after a loop is automatically past it.  Threading a
      --     counter is what made the restore look like the right move.
      (.forRange v lo hi b',
       { st' with cbase := if v.startsWith "#" then st'.cbase
                           else addN st.cbase (mulN (subN hi lo) u) })
  -- ★★ A CALL IS PASSED THE CALLER'S CURRENT POSITION, AND ADVANCES BY WHAT THE CALLEE WRITES.
  --   Passing a constant `0` (which is what a blanket append did) made every callee start its
  --   syndrome bands at bit 0, colliding with its caller's — the reader then measured the UNION at
  --   432 where this counter said 216, an exact factor of two that looked like double-counting and
  --   was actually an overlap.  Same shape as `AncBand.rebase`'s call arm.
  | st, .call nm args =>
      (.call nm (args ++ [st.cbase]),
       { st with cbase := addN st.cbase
                   (match A.find? (fun g => g.1 == nm) with
                    | none => .lit 0
                    | some (_, formals, use) => subst (formals.zip args) use) })
  | st, .stmt s =>
      match s with
      | .alloc r => (.stmt (.alloc r), { st with anc := bandOfRegion r })
      | .mergeOp t none =>
          let k := t.length
          let ck := mergeChecks D t
          let nm := "T" ++ toString st.n
          let ty := mergedTyName k
          let dataN := (t.map (fun _ =>
                         match D.families.head? with
                         | some fam => fam.code.n
                         | none => 0)).foldl (· + ·) 0
          -- ★★ `k` IS `operands − 1`, NOT 1.  Merging `m` patches and measuring ONE joint
          --   operator raises the stabilizer rank by exactly one, so the merged block holds one
          --   FEWER logical than the union.  Declaring 1 was right only for two-patch merges and
          --   silently wrong for `merged3`/`merged4` — and nothing checked it until `obMergedK`.
          (.stmt (.mergeOp t (some ⟨ty, nm, dataN, k - 1, st.anc⟩)),
           { st with seam := some (ty, nm, ck, t), n := st.n + 1 })
      -- ★ INSIDE A SEAM: the address is the block the merge bound.
      | .extract r none =>
          match st.seam with
          | none => (.stmt (.extract r none), st)
          | some (_, nm, ck, _) =>
              let hi := addN st.cbase (mulN r (.lit ck))
              let b : Band := ⟨st.cbase, hi⟩
              (.stmt (.extract r (some ⟨⟨nm, .lit 0, .lit 0⟩, b⟩)),
               { st with cbase := hi, lastC := b })
      -- ★★ A SINGLE-PATCH READ arrives already ADDRESSED (`Lower.readBlock`) with a placeholder
      --    band, because only a whole-program walk knows which bits are still free.  Its check
      --    count is ONE patch's, not a merged block's.
      | .extract r (some site) =>
          let ck := match D.families.head? with
                    | some fam => FormalRV.QParamQEC.checkCount fam.code
                    | none => 0
          let hi := addN st.cbase (mulN r (.lit ck))
          let b : Band := ⟨st.cbase, hi⟩
          (.stmt (.extract r (some ⟨site.blk, b⟩)), { st with cbase := hi, lastC := b })
      | .decode r none => (.stmt (.decode r (some st.lastC)), st)
      | .magic k c none => (.stmt (.magic k c (some st.anc)), st)
      -- ★★ THE SPLIT YIELDS WHAT THE MERGE TOOK.  Not a guess: `st.seam` carries the very
      --   `LTarget` the merge was built from, so "a split yields exactly what was merged" is a
      --   fact about this walk rather than a property someone has to check afterwards.
      | .split _ =>
          match st.seam with
          | none => (.stmt (.split none), st)
          | some (_, nm, _, t) => (.stmt (.split (some ⟨nm, t⟩)), { st with seam := none })
      | _ => (.stmt s, st)

/-- **PRUNE A LOOP OVER NOTHING.**

⚠ The lowering erases frame updates to `.skip`, so a `.qppm` loop whose body was entirely frames
becomes `forRange v lo hi .skip` — a loop that does nothing, which is a real program and NOT
writable: the surface has no empty block, and `for … :` with no body is a line the reader refuses
(`a scope holding nothing`).  Collapsing it is EXACT, not an approximation — zero repetitions of
nothing is nothing — and it is done here rather than in `Lower` so the drop ledger still sees the
frames it erased. -/
def prune : QECProg → QECProg
  | .skip => .skip
  -- ⚠ `free` is no longer in the language (owner).  Dropping it HERE rather than in `Render` means
  --   the text and the term agree; a printer that silently omitted a node would not.
  | .stmt .free => .skip
  | .stmt s => .stmt s
  | .seq a b =>
      match prune a, prune b with
      | .skip, y => y
      | x, .skip => x
      | x, y => .seq x y
  | .forRange v lo hi b =>
      match prune b with
      | .skip => .skip
      | b' => .forRange v lo hi b'
  | .call nm args => .call nm args

/-- The synthesised syndrome-base formal — the twin of `AncBand.abaseName`, and the `cbase` that
`13_gadget_call.qec` writes by hand. -/
def cbaseName : String := "cbase"

/-- Append the syndrome base to every call, mirroring `AncBand`'s ancilla base. -/
def addCArg (base : IdxExpr) : QECProg → QECProg
  | .skip => .skip
  | .stmt s => .stmt s
  | .seq a b => .seq (addCArg base a) (addCArg base b)
  | .forRange v lo hi b => .forRange v lo hi (addCArg base b)
  | .call nm args => .call nm (args ++ [base])

/-- **THE GADGET TABLE, FILLED AND REBASED IN DECLARATION ORDER.**

⚠⚠ WITHOUT THIS THE PROGRAM'S `c:` TOTAL IS SHORT BY EVERYTHING ITS GADGETS WRITE.  `cUsed`'s
`.call` arm reads an APPETITE table; handed an empty one it charges every call ZERO, so `10_DJ`
declared `c: 216` against a body the reader measured at 432 — exactly the gadget half, missing.
★ Declaration order is what makes one pass enough, the same C8 argument `AncBand.rebaseGadgets` and
`File.resolveEnv` both run on. -/
def fillGadgets (D : QecDecl) (gs : List File.Gadget) : Appetite × List File.Gadget :=
  gs.foldl
    (fun (acc : Appetite × List File.Gadget) g =>
      let A := acc.1
      let use := (usedOf D A { cbase := .lit 0 } g.body).1
      let body' := (fill D A { cbase := .var cbaseName } g.body).1
      (A ++ [(g.name, g.formals ++ [cbaseName], use)],
       acc.2 ++ [{ g with formals := g.formals ++ [cbaseName], body := body' }]))
    ([], [])

/-- **APPEND THE REGISTER BASE TO EVERY CALL.**

The reader's convention: a `Type[N] R` in a callee's signature becomes a synthesised index formal
`Rbase`, and the call site supplies its value.  A call the LOWERING built has only index arguments,
so it must be brought to the same shape or the printer and the reader disagree about arity.
⚠ `.lit 0` is the emitter's layout, not a guess: its single register starts at patch 0. -/
def addRegArg (base : IdxExpr) : QECProg → QECProg
  | .skip => .skip
  | .stmt s => .stmt s
  | .seq a b => .seq (addRegArg base a) (addRegArg base b)
  | .forRange v lo hi b => .forRange v lo hi (addRegArg base b)
  | .call nm args => .call nm (args ++ [base])

/-- The distinct merged types a program binds — what the emitter must put in `codes:`. -/
def mergedTypes (D : QecDecl) : QECProg → List (String × Nat × Nat)
  | .skip => []
  | .stmt (.mergeOp t _) =>
      let k := t.length
      [(mergedTyName k,
        (t.map (fun _ => match D.families.head? with | some f => f.code.n | none => 0)).foldl (· + ·) 0,
        k - 1)]
  | .stmt _ => []
  | .seq a b => mergedTypes D a ++ mergedTypes D b
  | .forRange _ _ _ b => mergedTypes D b
  | .call _ _ => []

end FormalRV.QParamQEC.SurfaceFill
