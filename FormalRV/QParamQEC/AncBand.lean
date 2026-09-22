/-
  FormalRV.QParamQEC.AncBand
  ──────────────────────────
  **Band allocation for the Lean resource AST.**

  The executable compiler uses `compiler/lib/rules1.ml` and its explicit physical bands.
  This utility supports the older resource AST and hand-authored QEC language examples.

  ## The defect this closes

  The retired Lean lowering allocated on a floorplan: `mergeAnc` at row 0, `mergeCorridor` at row 1,
  `yRegion` at row 2, `rotAnc` at row 3.  The `.qec` surface spells an ancilla allocation
  `alloc anc[lo,hi)`, which is `RegionE.rect (.lit 1) lo (hi - lo)` — **row 1 only**.  So every
  allocation the lowering produced was unspellable and printed as the poison marker
  `?band[row,col,width)`, which the reader refuses.  10,986 of them across the corpus.

  This module replaced those placeholder regions with addresses; it is not the OCaml compiler's
  allocation or quantum correctness certificate.

  ## ★★ THE CORPUS DECIDES THE CONVENTION — it is not invented here

  `FormalRV/Examples/QECLanguage/12_loop_seam.qec`, hand-written:

      program[q: 2*n, c: 48*n, anc: 5*n]:
        for 0 <= i < n:
          alloc anc[5*i, 5*i+5):

  and `13_gadget_call.qec` passes a base INTO a gadget as an explicit formal:

      gadget seam(a, b, abase, cbase):
        alloc anc[abase, abase+5):
      …
        seam(i, n+i, 5*i, 48*i)

  Read off that: an ancilla address is **never reused** — trip `i` gets its own band at `5*i` even
  though the band is FREED each trip — and the `anc:` header is the CUMULATIVE total, `5*n`.  Peak
  and cumulative therefore differ, which is exactly what `12_loop_seam`'s own header comment says
  (`progPeakTiles` uses `maxOver`, the header does not).  A gadget receives its base as an argument
  because a gadget body is lowered ONCE and called from several places.

  ## Why this is a POST-PASS and not a change to `lowerIn`

  The widths are already correct — they are in the placeholder regions.  Only the ADDRESS is
  missing, and an address is determined by what executes before the site, which is a property of
  the assembled `QECProg`.  Threading a base through `lowerIn` would compute the same thing while
  touching every arm of a 300-line function.

  No `sorry`, no `axiom`.  Definitions only; the pins live in `AncBandPins.lean`.
-/
import FormalRV.QParamQEC.File

namespace FormalRV.QParamQEC.AncBand

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC

/-! ## §1. Arithmetic that stays READABLE.

⚠ `0 + (i - 0)*5` and `5*i` are the same number and NOT the same artifact.  The whole point of the
`.qec` file is that a person reads it, so the base expressions are normalised as they are built.
These are the only simplifications made, and each is an identity over `Nat` INCLUDING monus —
nothing here relies on `IdxExpr` being a ring, which it is not (`sub` is truncated). -/

/-- The `+`-leaves of an expression — `((a + 1) + (5 + b))` becomes `[a, 1, 5, b]`. -/
def addLeaves : IdxExpr → List IdxExpr
  | .add a b => addLeaves a ++ addLeaves b
  | e => [e]

/-- `a + b`, with EVERY constant in the sum collected into one.

⚠⚠ **PAIRWISE FOLDING FOLDS ALMOST NOTHING, AND TWO ATTEMPTS AT IT FAILED HERE.**  Bases are built
by repeated `addN`, and the resulting tree is neither reliably left- nor right-nested — `abase + (1
+ (5 + (1 + …)))` in `20_Grover` — so cases keyed on `.add x (.lit m)` never fire.  The artifact
came out with a band whose endpoint read

    abase + 1 + 5 + 1 + 5 + 1 + 5 + 5 + 6 + … + (j - 1)*170 + … + 9 + 1

forty-odd terms, twice, on one line.  The VALUE is right and the file is unreadable, which in an
artifact whose whole purpose is to be audited is a defect, not a cosmetic complaint.

★ So the sum is FLATTENED, its literals are added up, and it is rebuilt as `symbolic… + constant`.
Sound because this is `Nat` ADDITION — associative and commutative — and `addN` never sees a
subtraction: `subN` is separate, and monus is exactly why the two are not merged. -/
def addN (a b : IdxExpr) : IdxExpr :=
  match a, b with
  -- ⚠⚠ O(1) FAST PATHS, AND THEY ARE NOT AN OPTIMISATION DETAIL.  The general path FLATTENS both
  --   sides, so adding to a running base re-walks the whole accumulated sum every time — quadratic
  --   in TERM SIZE, and the bases in `30_MeasAdder`'s gadgets grow to hundreds of terms.  The
  --   emitter stopped finishing on it.
  -- ★ These three cases preserve the SAME normal form (`symbolic… + lit`) the flatten path
  --   produces, so nothing downstream can tell which path built a term.
  | .lit 0, _ => b
  | _, .lit 0 => a
  | .lit m, .lit n => .lit (m + n)
  | .add x (.lit m), .lit n => .add x (.lit (m + n))
  | .lit n, .add x (.lit m) => .add x (.lit (m + n))
  | _, _ =>
  let ls := addLeaves a ++ addLeaves b
  let c := (ls.filterMap (fun e => match e with | .lit n => some n | _ => none)).foldl (· + ·) 0
  let syms := ls.filter (fun e => match e with | .lit _ => false | _ => true)
  match syms with
  | [] => .lit c
  | s :: ss => if c == 0 then ss.foldl .add s else .add (ss.foldl .add s) (.lit c)

/-- `a * b`, with `0` and `1` absorbed. -/
def mulN : IdxExpr → IdxExpr → IdxExpr
  | .lit 0, _ => .lit 0
  | _, .lit 0 => .lit 0
  | .lit 1, b => b
  | a, .lit 1 => a
  | .lit m, .lit n => .lit (m * n)
  | a, b => .mul a b

/-- `a - b`, with `- 0` absorbed. -/
def subN : IdxExpr → IdxExpr → IdxExpr
  | a, .lit 0 => a
  | .lit m, .lit n => .lit (m - n)
  | a, b => .sub a b

/-- **SUBSTITUTION** — `e[formals := args]`.  Needed because a gadget's ancilla appetite is an
expression in its OWN formals, and a call site has to know what that comes to in ITS scope.

⚠ A formal not in the list is left alone rather than defaulted: an unbound name evaluates to `0`
and a silent `0` here would under-state a call's ancilla by exactly the amount nobody noticed. -/
def subst (σ : List (String × IdxExpr)) : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var v => match σ.find? (fun p => p.1 == v) with
              | some (_, e) => e
              | none => .var v
  | .add a b => addN (subst σ a) (subst σ b)
  | .sub a b => subN (subst σ a) (subst σ b)
  | .mul a b => mulN (subst σ a) (subst σ b)
  | .pow a b => .pow (subst σ a) (subst σ b)
  | .div a b => .div (subst σ a) (subst σ b)
  | .mod a b => .mod (subst σ a) (subst σ b)
  | .arr nm i => .arr nm (subst σ i)
  | .tableMax nm i => .tableMax nm (subst σ i)
  | .ifLt x y a b => .ifLt (subst σ x) (subst σ y) (subst σ a) (subst σ b)
  | .recBand lo hi st => .recBand (subst σ lo) (subst σ hi) (subst σ st)

/-! ## §1b. ★ NORMALISING EVERY INDEX THE ARTIFACT PRINTS.

⚠ `addN`/`mulN`/`subN` fold only where THIS module builds an expression.  Most indices come from
elsewhere — `ofGExpr` translating the `.qppm`, and the retired lowering building a width
with a RAW `.sub` — so the emitted text carried

    magic |T> x(tSynth[k + 1 + 2]) -> anc[abase + (synthAnc[k + 1 + 2] - 0), …)

`k + 1 + 2` never folded to `k + 3`, and `- 0` never disappeared, because nothing normalised the
terms that were not built here.  The VALUE was right and the artifact is what a person audits.

★ `normIdx` re-folds an expression bottom-up through the SAME three combinators, so there is one
notion of "simplified" and not a second one that could disagree. -/

/-- Fold an index expression bottom-up. -/
def normIdx : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var v => .var v
  | .add a b => addN (normIdx a) (normIdx b)
  | .sub a b => subN (normIdx a) (normIdx b)
  | .mul a b => mulN (normIdx a) (normIdx b)
  | .pow a b => .pow (normIdx a) (normIdx b)
  | .div a b => .div (normIdx a) (normIdx b)
  | .mod a b => .mod (normIdx a) (normIdx b)
  | .arr nm i => .arr nm (normIdx i)
  | .tableMax nm i => .tableMax nm (normIdx i)
  | .ifLt x y a b => .ifLt (normIdx x) (normIdx y) (normIdx a) (normIdx b)
  | .recBand lo hi st => .recBand (normIdx lo) (normIdx hi) (normIdx st)

def normRegion : RegionE → RegionE
  | .rect r c w => .rect (normIdx r) (normIdx c) (normIdx w)
  | .cells cs => .cells (cs.map (fun c => (normIdx c.1, normIdx c.2)))

def normBand (b : Band) : Band := ⟨normIdx b.lo, normIdx b.hi⟩

def normFac (f : LFactor) : LFactor := ⟨normIdx f.patch, normIdx f.logical, f.kind⟩

def normStmt : QECStmt → QECStmt
  | .alloc r => .alloc (normRegion r)
  | .free => .free
  | .request g => .request (normRegion g)
  | .release => .release
  | .mergeOp t b =>
      .mergeOp (t.map normFac) (b.map (fun m => { m with anc := normBand m.anc }))
  | .condMerge sel a b => .condMerge (sel.map normIdx) (a.map normFac) (b.map normFac)
  | .mergeBatch ts => .mergeBatch (ts.map (fun t => t.map normFac))
  | .extract r st =>
      .extract (normIdx r)
        (st.map (fun e => ⟨⟨e.blk.family, normIdx e.blk.block, normIdx e.blk.logical⟩, normBand e.dst⟩))
  | .split st => .split (st.map (fun p => { p with yields := p.yields.map normFac }))
  | .decode r sr => .decode (normIdx r) (sr.map normBand)
  | .magic k c d => .magic k (normIdx c) (d.map normBand)
  -- the three statements `QEC/Kernel/Syntax.lean` gained after this normaliser was written (the
  -- committed text lacked them and did not compile): normalised like their siblings
  | .frameUpd t => .frameUpd (t.map normFac)
  | .condFrame sel t => .condFrame (sel.map normIdx) (t.map normFac)
  | .ppmRot neg axis e m anc bits r =>
      .ppmRot neg (axis.map normFac) (normIdx e) (normIdx m) (normBand anc) (normBand bits) (normIdx r)

/-- **THE WHOLE PROGRAM, NORMALISED.** -/
def normProg : QECProg → QECProg
  | .skip => .skip
  | .stmt s => .stmt (normStmt s)
  | .seq a b => .seq (normProg a) (normProg b)
  | .forRange v lo hi b => .forRange v (normIdx lo) (normIdx hi) (normProg b)
  | .call nm args => .call nm (args.map normIdx)

/-! ## §2. How much ancilla a program wants. -/

/-- The SIZE of a footprint.  ⚠ `cells` is an explicit tile list, so its size is its length — a
literal, and the one case where the answer is not already symbolic. -/
def widthOf : RegionE → IdxExpr
  | .rect _ _ w => w
  | .cells cs => .lit cs.length

/-- The name a gadget's synthesised ancilla-base formal gets.

★ A PLAIN, READABLE NAME, matching `13_gadget_call.qec`'s hand-written `abase` — not a `#`-prefixed
one.  `#` binders are unwritable by construction (`clean` strips them), which is right for the
`iteProg`/`callProg` desugarings that must never be read back, and wrong here: this formal IS part
of the gadget's published signature and a person has to be able to write the call. -/
def abaseName : String := "abase"

/-- A gadget's ancilla appetite, as an expression over its formals. -/
abbrev Appetite := List (String × List String × IdxExpr)

/-- **TOTAL ancilla consumed**, symbolically.

★ `forRange` MULTIPLIES rather than taking a max, and that is the never-reuse convention: trip `i`
gets a band the earlier trips do not share, so `n` trips of a 5-tile body span `5*n` addresses even
though only 5 are live at once. The PEAK column (`Resource.progPeakTiles`, which uses `maxOver`) is
the one that answers the other question, and the two are supposed to disagree. -/
def ancUsed (A : Appetite) : QECProg → IdxExpr
  | .skip => .lit 0
  | .stmt (.alloc r) => widthOf r
  | .stmt _ => .lit 0
  | .seq a b => addN (ancUsed A a) (ancUsed A b)
  -- ⚠⚠ A `#`-PREFIXED BINDER IS NOT A LOOP.  `iteProg` encodes `if g:` as `forRange "#g<ln>" 0 g`
  --   and `callProg` encodes an argument snapshot the same way; both run AT MOST ONCE.  Multiplying
  --   by the GUARD put the guard expression into the total — and `10_DJ`'s guard is `a/2^i%2`, so
  --   the file's `anc:` header came out mentioning `i`, a loop variable that is UNBOUND at top
  --   level and therefore reads as **0**.  A header that silently evaluates to zero is exactly the
  --   plausible-number defect.  One trip is also the honest UPPER bound for addressing: a branch
  --   that is not taken leaves a gap, never an overlap.
  | .forRange v lo hi b =>
      if v.startsWith "#" then ancUsed A b else mulN (subN hi lo) (ancUsed A b)
  | .call nm args =>
      match A.find? (fun g => g.1 == nm) with
      | none => .lit 0
      | some (_, formals, use) => subst (formals.zip args) use

/-! ## §3. Handing out the addresses. -/

/-- **REBASE.**  Every `.alloc` gets the address of everything that ran before it.

The three structural cases are the whole allocator:

* `seq a b` — `b` starts where `a` finished, so its base is `base + ancUsed a`;
* `forRange v lo hi b` — trip `v` starts `(v - lo)` bodies in, so its base is
  `base + (v - lo) * ancUsed b`.  At `lo = 0` and a 5-tile body this prints `5*i`, which is
  `12_loop_seam.qec` exactly;
* `call nm args` — the base is PASSED, as one more argument, because the callee was lowered once
  and cannot know its caller.  `13_gadget_call.qec` writes that argument by hand.

⚠ The ROW becomes `.lit 1` and the column becomes the base.  That is not a relabelling: row 1 is
what `File.ancRegionE` means by `anc[lo,hi)`, so this is the step that makes the region SPELLABLE.
The floorplan's rows 0/2/3 carried no information the band does not — they were placeholders. -/
def rebase (A : Appetite) (base : IdxExpr) : QECProg → QECProg
  | .skip => .skip
  | .stmt (.alloc r) => .stmt (.alloc (.rect (.lit 1) base (widthOf r)))
  | .stmt s => .stmt s
  | .seq a b => .seq (rebase A base a) (rebase A (addN base (ancUsed A a)) b)
  | .forRange v lo hi b =>
      -- ★ Same rule as `ancUsed`: a `#` binder runs once, so its body starts where the enclosing
      --   scope did rather than advancing by a trip index that does not exist.
      if v.startsWith "#" then .forRange v lo hi (rebase A base b)
      else .forRange v lo hi (rebase A (addN base (mulN (subN (.var v) lo) (ancUsed A b))) b)
  | .call nm args => .call nm (args ++ [base])

/-- **THE GADGET TABLE, REBASED IN DECLARATION ORDER.**

Each gadget's body is rebased against `.var "abase"` — its own new final formal — and its appetite
is recorded so a LATER gadget calling it can price the call.  ★ Declaration order is what makes one
pass enough, and it is the same C8 argument `File.resolveEnv` runs on.

⚠ **EVERY gadget gains the formal, including one that allocates nothing.**  A signature that
depended on whether the body happened to contain an `alloc` would change when an unrelated edit
added one, silently breaking every call site. -/
def rebaseGadgets (gs : List File.Gadget) : Appetite × List File.Gadget :=
  gs.foldl
    (fun (acc : Appetite × List File.Gadget) g =>
      let A := acc.1
      let use := ancUsed A g.body
      let body' := rebase A (.var abaseName) g.body
      (A ++ [(g.name, g.formals ++ [abaseName], use)],
       acc.2 ++ [{ g with formals := g.formals ++ [abaseName], body := body' }]))
    ([], [])

/-- **THE WHOLE FILE.**  Gadgets first, then the program against their appetites, starting at 0.
Returns the rebased gadgets, the rebased program, and the `anc:` header the file must declare. -/
def rebaseFile (gs : List File.Gadget) (p : QECProg) :
    List File.Gadget × QECProg × IdxExpr :=
  let (A, gs') := rebaseGadgets gs
  (gs', rebase A (.lit 0) p, ancUsed A p)

end FormalRV.QParamQEC.AncBand
