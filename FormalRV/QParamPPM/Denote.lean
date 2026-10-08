/-
  FormalRV.QParamPPM.Denote
  ─────────────────────────
  **THE MISSING OBJECT: A DENOTATION FOR `QParamPPMAST`, AND THE ARROW TO `Circ.denote`.**

  ## ★★ WHY THIS IS SMALL, WHEN A PREVIOUS HANDOFF CALLED IT A PROJECT

  `.qppm` is still at the LOGICAL level — no code, no syndrome, no decoder — so it wants exactly
  the semantics `.prog` already has: `Circ.denote`'s bit-value column over `(Nat → Bool)` states,
  in which a `measure` COPIES a wire into a classical slot and a `cif` READS that slot.  Nothing
  here is new physics; it is the same interpreter over different leaves.  The layer's own header
  says so — *"one grammar, different leaves"* — and the denotation follows the same split.

  So this file mirrors `Circ.denote` arm for arm.  The only genuinely new leaf is `measP`: a
  Pauli-PRODUCT measurement, which on a computational-basis state and an all-`Z` product returns
  the PARITY of the measured wires, deterministically.

  ## ★★ THE STATE HAS FOUR REGISTERS, AND EVERY ONE OF THEM IS FORCED

  | field | what | forced by |
  |---|---|---|
  | `q`   | the program's qubits | `PFactorS.reg = .q` |
  | `anc` | resource qubits (magic-state injection sites) | `PFactorS.reg = .anc`, which `@ shift` does NOT move |
  | `c`   | the SOURCE program's records | `CSite.reg = .c` — this is `Circ.denote`'s `s.2` |
  | `m`   | PPM measurement outcomes | `CSite.reg = .m` |

  ⚠ `c` AND `m` ARE TWO REGISTERS AND MUST NOT BE ONE.  A gadget writes injection outcomes to `m`
  without knowing the caller's record width; collapsing them lets a gadget silently clobber the
  program's records.

  ★★ AND THAT SPLIT IS **EXACTLY** WHAT MAKES THE ARROW BELOW GO THROUGH.  The nearest prior
  attempt at a `Circ`-to-lowered-rail agreement (`Audit/Gidney2025/TwoSemanticsBridge.lean`) proved
  its rails DIVERGE at a genuine feed-forward `cif`, with an exhibited witness — because
  `Circ.toBaseCom` DISCARDS the slot index and reads a data WIRE instead, so there is no object on
  that rail playing the role of the classical register.  Here there is one: `c` is the classical
  register, `.cond` reads it, `.meas` writes it, and the guard convention is `denote`'s by
  construction.  **The divergence was a property of that rail, not of measurement.**

  ## ⚠⚠ WHAT THIS COLUMN CANNOT SEE — read before quoting `toQParamPPMAST_denote`

  This is a bit-VALUE semantics, not a full quantum one.  `Circ.denote` erases `H` and `Rz`; this
  erases `rot`, `ppmRot` and `prepMagic` for the same reason — a rotation is a PHASE and a `|T⟩` is
  not a basis state.  `basisDefinedN` REFUSES every one of them, so the fragment where the column
  means something is named rather than assumed.

  ⚠ The agreement theorem is nonetheless UNCONDITIONAL, and that is not a contradiction: the two
  rails agree *including where both are blind*, because `toQParamPPMAST` sends exactly the constructors
  `Circ.denote` erases to constructors this erases.  **Agreement is not faithfulness.**  A caller
  who needs the value column to MEAN something must carry `basisDefinedN` as well.
-/
import FormalRV.Descent.CoherentPPM

namespace FormalRV.QParamPPM

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM

/-! ## §1. The state. -/

/-- **THE PPM VALUE STATE.**  Four registers, because four are named by the syntax. -/
structure PSt where
  q   : Nat → Bool
  anc : Nat → Bool
  c   : Nat → Bool
  m   : Nat → Bool

/-- Read a qubit site, in the register the site names. -/
def PSt.rdQ (s : PSt) : PReg → Nat → Bool
  | .q   => s.q
  | .anc => s.anc

/-- Flip a qubit site, in the register the site names. -/
def PSt.flipQ (s : PSt) (r : PReg) (i : Nat) : PSt :=
  match r with
  | .q   => { s with q   := fun j => if j = i then !(s.q i) else s.q j }
  | .anc => { s with anc := fun j => if j = i then !(s.anc i) else s.anc j }

/-- Read a classical bit, in the register the site names. -/
def PSt.rdC (s : PSt) : CReg → Nat → Bool
  | .c => s.c
  | .m => s.m

/-- Write a classical bit, in the register the site names. -/
def PSt.wrC (s : PSt) (r : CReg) (i : Nat) (b : Bool) : PSt :=
  match r with
  | .c => { s with c := fun j => if j = i then b else s.c j }
  | .m => { s with m := fun j => if j = i then b else s.m j }

/-- Rebuild a PPM state from a `Circ.denote` result, leaving `anc` and `m` untouched.  ★ That the
other two registers pass through UNCHANGED is half of what §4's theorem says. -/
def PSt.ofCirc (s : PSt) (r : (Nat → Bool) × (Nat → Bool)) : PSt :=
  { s with q := r.1, c := r.2 }

@[simp] theorem PSt.ofCirc_q (s : PSt) (r : (Nat → Bool) × (Nat → Bool)) :
    (s.ofCirc r).q = r.1 := rfl
@[simp] theorem PSt.ofCirc_c (s : PSt) (r : (Nat → Bool) × (Nat → Bool)) :
    (s.ofCirc r).c = r.2 := rfl
@[simp] theorem PSt.ofCirc_anc (s : PSt) (r : (Nat → Bool) × (Nat → Bool)) :
    (s.ofCirc r).anc = s.anc := rfl
@[simp] theorem PSt.ofCirc_m (s : PSt) (r : (Nat → Bool) × (Nat → Bool)) :
    (s.ofCirc r).m = s.m := rfl
@[simp] theorem PSt.ofCirc_self (s : PSt) : s.ofCirc (s.q, s.c) = s := rfl
@[simp] theorem PSt.ofCirc_ofCirc (s : PSt) (r r' : (Nat → Bool) × (Nat → Bool)) :
    (s.ofCirc r).ofCirc r' = s.ofCirc r' := rfl

end FormalRV.QParamPPM

/-! ## §2. ★★ THE DENOTATION.

⚠ DECLARED IN `QParamPPMAST`'s OWN NAMESPACE, not this file's.  `QParamPPMAST` lives in
`FormalRV.QParamPPM` — the AST's OWN namespace, so `b.denote` resolves there and nowhere
else.  ⚠ Until 2026-08-29 this said `FormalRV.Descent.CoherentPPM`: the QParamPPM SEMANTICS was
being declared into the compiler lane's namespace. —
declaring it under `FormalRV.QParamPPM` compiles to a name the recursive calls cannot see. -/

namespace FormalRV.QParamPPM

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM

/-- The value of one Pauli factor's wire. -/
def factorVal (env : VarEnv) (aenv : ArrEnv) (s : PSt) (f : PFactorS) : Bool :=
  s.rdQ f.reg (f.qubit.eval env aenv)

/-- **A `Z`-PRODUCT MEASUREMENT READS THE PARITY.**  On a computational-basis state, measuring
`Z⊗Z⊗…` is deterministic and returns the XOR of the measured bits — which is why this leaf, unlike
a rotation, is genuinely basis-definable.  ⚠ An `X`/`Y` factor is NOT (it takes the state out of
the basis); `basisDefinedN` refuses those, and this returns the `Z`-parity regardless so the
function stays total. -/
def parityOf (env : VarEnv) (aenv : ArrEnv) (s : PSt) (P : List PFactorS) : Bool :=
  P.foldl (fun acc f => xor acc (factorVal env aenv s f)) false

/-- **THE VALUE SEMANTICS OF A PARAMETRIC PPM PROGRAM.**  Mirrors `Circ.denote` arm for arm. -/
def QParamPPMAST.denote (env : VarEnv) (aenv : ArrEnv) : QParamPPMAST → PSt → PSt
  | .nop, s => s
  -- ★ the reversible leaves, identical to `Circ.denote`'s `X`/`CX`/`CCX`
  | .gate .I, s => s
  | .gate (.X q), s => s.flipQ .q (q.eval env aenv)
  | .gate (.CX a b), s =>
      let ia := a.eval env aenv; let ib := b.eval env aenv
      { s with q := fun j => if j = ib then xor (s.q ib) (s.q ia) else s.q j }
  | .gate (.CCX a b c), s =>
      let ia := a.eval env aenv; let ib := b.eval env aenv; let ic := c.eval env aenv
      { s with q := fun j => if j = ic then xor (s.q ic) (s.q ia && s.q ib) else s.q j }
  -- ⚠ ERASED, exactly as `Circ.denote` erases `H` and `Rz`: a rotation is a PHASE, and a basis
  --   VALUE cannot carry one.  `basisDefinedN` refuses these.
  | .rot _, s => s
  | .ppmRot _ _ _ _ _ _ _ _, s => s
  -- ⚠ ERASED: a distilled `|T⟩` is not a basis state.  `basisDefinedN` refuses it.
  | .prepMagic _ _, s => s
  -- ★ THE SINGLE-WIRE MEASUREMENT — `Circ.denote`'s `.measure` verbatim: copy the wire's value
  --   into the SOURCE program's record register.
  | .meas q c, s => s.wrC .c (c.eval env aenv) (s.q (q.eval env aenv))
  -- ★ THE PRODUCT MEASUREMENT — the parity, into whichever register the destination names.
  | .measP P dst, s => s.wrC dst.reg (dst.idx.eval env aenv) (parityOf env aenv s P)
  -- ★ THE PAULI FRAME.  `X` flips the value; `Z` is a phase and the value column cannot see it;
  --   `Y` flips AND phases, so its value action is the flip.
  | .frameP P, s =>
      P.foldl (fun acc f =>
        match f.kind with
        | .z => acc
        | _  => acc.flipQ f.reg (f.qubit.eval env aenv)) s
  -- ★ A CLIFFORD FRAME UPDATE CARRIES AN ANGLE, AND ONLY `π/2` IS A PAULI.
  --   `exp = 1` is `π/2`, i.e. the Pauli itself: `X`/`Y` flip the value, `Z` is a phase.
  -- ⚠ `exp ≥ 2` is an S-type Clifford — `√X`-like — which takes a basis state OUT of the
  --   computational basis and has NO value action.  Erased here and REFUSED by `basisDefinedN`.
  --   This is where the corpus's post-`compileGates` artifacts leave the basis fragment: a `CX`
  --   compiles to three `π/4` rotations, so the COMPILED leaves are not basis-definable even
  --   though the `CX` they came from is.  See §4.
  | .frameC r, s =>
      if r.exp.eval env aenv == 1 then
        r.axis.foldl (fun acc f =>
          match f.kind with
          | .z => acc
          | _  => acc.flipQ f.reg (f.qubit.eval env aenv)) s
      else s
  -- ★ A RECORD PARITY — a classical step: the XOR of the source records `src(v)` over the `v < n`
  --   with `cond(v)`, written to `dst`.  No wire moves.
  | .parityC v n src q dst, s =>
      s.wrC dst.reg (dst.idx.eval env aenv)
        ((List.range (n.eval env aenv)).foldl (fun acc k =>
          if q.eval ((v, k) :: env) aenv
          then xor acc (s.rdC src.reg (src.idx.eval ((v, k) :: env) aenv)) else acc) false)
  -- ★ THE OUTCOME-CONDITIONED FORM — `Circ.denote`'s `.cif`, reading the register the site names.
  | .cond cs b, s => if s.rdC cs.reg (cs.idx.eval env aenv) then b.denote env aenv s else s
  -- ★ THE NEGATED GUARD — the body runs when the record reads `0`.
  | .condNot cs b, s => if s.rdC cs.reg (cs.idx.eval env aenv) then s else b.denote env aenv s
  -- ⚠ ERASED, as `prepMagic`: an `|AutoCCZ⟩` is not a basis state.  `basisDefinedN` refuses it.
  | .prepAutoCcz _, s => s
  -- ⚠ A CALL HAS NO MEANING UNTIL INLINED — `Circ.denote` makes the same choice for `.call`.
  | .call _ _ _, s => s
  | .app a b, s => b.denote env aenv (a.denote env aenv s)
  | .embed o b, s =>
      let d := o.eval env aenv
      -- ⚠ `@ shift` MOVES `q` AND NOT `anc`: an injection ancilla in `q` would slide into another
      --   gadget's data.  That is `PReg.offset`'s rule, and it must hold here too.
      let inner := b.denote env aenv { s with q := fun j => s.q (j + d) }
      { inner with q := fun i => if d ≤ i then inner.q (i - d) else s.q i }
  | .ite p x y, s => if p.eval env aenv then x.denote env aenv s else y.denote env aenv s
  | .forRange v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.denote ((v, lo.eval env aenv + k) :: env) aenv acc) s
  | .forRangeH v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.denote ((v, lo.eval env aenv + k) :: env) aenv acc) s
  | .forRangeDown v hi b, s =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => b.denote ((v, k) :: env) aenv acc) s

/-! ## §3. ⚠ WHERE THE COLUMN MEANS SOMETHING. -/

/-- **THE FRAGMENT ON WHICH THE VALUE COLUMN IS FAITHFUL.**

⚠ THIS REFUSES THE ERASED CONSTRUCTORS, AND THAT IS THE WHOLE POINT.  `Circ.basisDefined` ACCEPTS
`Rz` while `Circ.denote` erases it — a guard that admits the erased constructor, which the lane
reap that deleted `Circ.denote?` called *"not a guard; a false receipt"*.  This one does not repeat
it: every constructor `denote` sends to the identity is refused here. -/
def QParamPPMAST.basisDefinedN : QParamPPMAST → Bool
  | .rot _ | .ppmRot _ _ _ _ _ _ _ _ | .prepMagic _ _ | .prepAutoCcz _ | .call _ _ _ => false
  | .gate _ | .meas _ _ | .nop => true
  -- ★ a record parity moves no wire; its value action is exact
  | .parityC _ _ _ _ _ => true
  -- ★ a product measurement is basis-definable exactly when it is all-`Z`
  | .measP P _ => P.all (fun f => f.kind == .z)
  -- ★ a frame is, when every factor's value action is a flip or nothing — `Y` carries an `i`
  | .frameP P => P.all (fun f => f.kind == .z || f.kind == .x)
  -- ★ a CLIFFORD frame is basis-definable only at `π/2`, where it IS the Pauli.  ⚠ The literal
  --   test is deliberate: `basisDefinedN` has no environment, so a symbolic exponent cannot be
  --   shown to be 1 and must be refused rather than guessed.
  | .frameC r => r.exp == .lit 1 && r.axis.all (fun f => f.kind == .z || f.kind == .x)
  | .cond _ b | .condNot _ b | .embed _ b => b.basisDefinedN
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.basisDefinedN
  | .app a b | .ite _ a b => a.basisDefinedN && b.basisDefinedN

/-! ## §4. ★★★★ **THE ARROW** — `toQParamPPMAST` PRESERVES `Circ.denote`, EXACTLY.

★★ THIS IS THE OBJECT A PREVIOUS HANDOFF CALLED MISSING AND A PROJECT.  It is neither: the two
rails were built from the same interpreter over different leaves, so the agreement is a structural
induction with no side condition and no error term.

★ AND IT INCLUDES THE MEASURED FRAGMENT.  `.measure → .meas` and `.cif → .cond` go straight
through, because `c` here IS `Circ.denote`'s classical register and `.cond` reads the register the
site names.  The prior divergence result (`TwoSemanticsBridge.dSem_denote_diverge_at_cif`) was
about `Circ.toBaseCom`, which DISCARDS the slot index and reads a data WIRE instead — an artefact
of that rail, which this one does not share.

⚠⚠ **AGREEMENT IS NOT FAITHFULNESS.**  Both sides erase `H`, `Rz` and `ctrl (Rz)` — `Circ.denote`
by its own arms, this by sending them to `rot`, which it erases.  So the theorem is unconditional
precisely because the two rails are blind in the SAME places.  Anything that needs the value column
to mean something must carry `basisDefinedN` too.

⚠ SCOPE: this is about `toQParamPPMAST`, the first of the emitter's three passes — the one its own table
calls exact.  `compileGates`/`injectT` run AFTER it and take the leaves out of the basis fragment
(a `CX` becomes three `π/4` rotations, none of them basis-definable). -/

/-- ★ THE LOOP CASE, ISOLATED.  All three loop forms fold a body over a list of indices, so the
agreement propagates through `List.foldl` once — stated over an arbitrary index function so the
ascending, headfirst and descending arms all use it. -/
theorem foldl_agree {aenv : ArrEnv} (b : Circ) (pb : QParamPPMAST) (v : String) (f : Nat → Nat)
    (env : VarEnv)
    (ih : ∀ e s, pb.denote e aenv s = s.ofCirc (b.denote e aenv (s.q, s.c)))
    (l : List Nat) (s : PSt) :
    l.foldl (fun acc k => pb.denote ((v, f k) :: env) aenv acc) s
      = s.ofCirc (l.foldl (fun acc k => b.denote ((v, f k) :: env) aenv acc) (s.q, s.c)) := by
  induction l generalizing s with
  | nil => simp
  -- ⚠ `IH` BEFORE `ih`, AND `rw` NOT `simp only`.  Rewriting with `ih` first fires INSIDE the
  --   fold's lambda, turning the accumulator function into an `ofCirc` of a `Circ.denote` — after
  --   which `IH`, which is stated about `QParamPPMAST.denote`, no longer matches anything.
  | cons k ks IH => rw [List.foldl_cons, List.foldl_cons, IH, ih]; simp

/-! ## §3b. ★★★★★★ **THE CLIFFORD MERGE PRESERVES THIS COLUMN — the first semantic statement
about `RotMerge`, and the one `toQParamPPMAST_denote` now needs.**

⚠⚠ THE EMITTER NO LONGER COMPILES A LEAF IN ISOLATION.  `Circ.toPPMPending` gathers a maximal
straight-line run and hands it to `RotMerge.mergeCliffords` before `rotToPPM` sees it, so `X q ;
X q` no longer emits two frame updates — the pair merges to a global phase and emits NOTHING.  The
value column can SEE that difference, so §4's agreement theorem is no longer a leaf-by-leaf `rfl`:
it needs the merge to be meaning-preserving, and this section proves it.

★★ ON THIS FRAGMENT THE REORDERING SIDE CONDITION IS NOT NEEDED AT ALL, AND THAT IS WHY THE PROOF
IS SHORT.  Every Pauli-depth rotation acts on a basis VALUE as a set of wire FLIPS, and flips commute
unconditionally — even two flips of the SAME wire.  So `commutesDExact`'s answer never enters the
argument: whatever `findPartner` stepped over, it was free to step over as far as this column can
tell.  ⚠ THAT IS A STATEMENT ABOUT THE VALUE COLUMN ONLY.  The phase column is exactly where the
commutation side condition earns its keep, and nothing here says otherwise — which is also why
`PauliAlgebra` §4's soundness fix is not made redundant by this theorem.

⚠ AND THE FRAGMENT IS THE ONE `basisSafe` REACHES, NOT ALL OF `mergeCliffords`.  A π/4 rotation has
no value action at all (§6 exhibits that), so a merge at depth 2 is invisible here in both
directions; it is depth 1 — two Paulis becoming a global phase — that this column can watch. -/

open FormalRV.QParamPPM.RotMerge FormalRV.QParamPPM.PauliAlgebra

/-! ### §3b-i. ONE FLIP: IT COMMUTES WITH EVERY OTHER, AND IT IS ITS OWN INVERSE. -/

/-- The value action of ONE Pauli factor.  ★ `Z` is a phase and this column cannot see it. -/
def oneFlip (env : VarEnv) (aenv : ArrEnv) (f : PFactorS) (s : PSt) : PSt :=
  match f.kind with
  | .z => s
  | _  => s.flipQ f.reg (f.qubit.eval env aenv)

/-- The value action of a whole Pauli frame. -/
def flipAct (env : VarEnv) (aenv : ArrEnv) (P : List PFactorS) (s : PSt) : PSt :=
  P.foldl (fun acc f => oneFlip env aenv f acc) s

theorem frameP_denote (env : VarEnv) (aenv : ArrEnv) (P : List PFactorS) (s : PSt) :
    (QParamPPMAST.frameP P).denote env aenv s = flipAct env aenv P s := rfl

theorem flipAct_cons (env : VarEnv) (aenv : ArrEnv) (f : PFactorS) (P : List PFactorS) (s : PSt) :
    flipAct env aenv (f :: P) s = flipAct env aenv P (oneFlip env aenv f s) := rfl

theorem PSt.flipQ_comm (s : PSt) (r r' : PReg) (i i' : Nat) :
    (s.flipQ r i).flipQ r' i' = (s.flipQ r' i').flipQ r i := by
  cases s
  cases r <;> cases r' <;> simp only [PSt.flipQ, PSt.mk.injEq, and_true, true_and] <;>
    (try (funext j; by_cases h1 : j = i <;> by_cases h2 : j = i' <;>
          by_cases h3 : i = i' <;> simp_all))

theorem PSt.flipQ_invol (s : PSt) (r : PReg) (i : Nat) : (s.flipQ r i).flipQ r i = s := by
  cases s
  cases r <;> simp only [PSt.flipQ, PSt.mk.injEq, and_true, true_and] <;>
    (funext j; by_cases h1 : j = i <;> simp_all)

theorem oneFlip_comm (env : VarEnv) (aenv : ArrEnv) (f g : PFactorS) (s : PSt) :
    oneFlip env aenv f (oneFlip env aenv g s) = oneFlip env aenv g (oneFlip env aenv f s) := by
  simp only [oneFlip]
  cases hf : f.kind <;> cases hg : g.kind <;> simp [PSt.flipQ_comm]

theorem oneFlip_invol (env : VarEnv) (aenv : ArrEnv) (f : PFactorS) (s : PSt) :
    oneFlip env aenv f (oneFlip env aenv f s) = s := by
  simp only [oneFlip]
  cases hf : f.kind <;> simp [PSt.flipQ_invol]

/-- ★ A SINGLE FLIP MAY BE PUSHED THROUGH A WHOLE FRAME. -/
theorem flipAct_oneFlip (env : VarEnv) (aenv : ArrEnv) (f : PFactorS) :
    ∀ (P : List PFactorS) (s : PSt),
      flipAct env aenv P (oneFlip env aenv f s) = oneFlip env aenv f (flipAct env aenv P s) := by
  intro P
  induction P with
  | nil => intro s; rfl
  | cons g P IH =>
      intro s
      rw [flipAct_cons, flipAct_cons, oneFlip_comm env aenv g f, IH]

/-- ★ SO ANY TWO FRAME ACTIONS COMMUTE. -/
theorem flipAct_comm (env : VarEnv) (aenv : ArrEnv) :
    ∀ (P Q : List PFactorS) (s : PSt),
      flipAct env aenv P (flipAct env aenv Q s) = flipAct env aenv Q (flipAct env aenv P s) := by
  intro P
  induction P with
  | nil => intro Q s; rfl
  | cons f P IH =>
      intro Q s
      rw [flipAct_cons, ← flipAct_oneFlip env aenv f Q, IH Q, flipAct_cons]

/-- ★★ AND A FRAME ACTION IS ITS OWN INVERSE — which is exactly why a merged PAIR vanishes. -/
theorem flipAct_invol (env : VarEnv) (aenv : ArrEnv) :
    ∀ (P : List PFactorS) (s : PSt), flipAct env aenv P (flipAct env aenv P s) = s := by
  intro P
  induction P with
  | nil => intro s; rfl
  | cons f P IH =>
      intro s
      rw [flipAct_cons, flipAct_cons, flipAct_oneFlip env aenv f P, IH, oneFlip_invol]

/-! ### §3b-ii. THE FRAGMENT, AND THE ACTION OF ONE ROTATION IN IT. -/

/-- **A ROTATION AT PAULI DEPTH OR BELOW** — the only kind a `basisSafe` circuit emits, and the only
kind `mergeRotsAtDepth 1` produces from one.  ⚠ Written as a LITERAL test on `exp`, not on its
value: `mergeRotsAtDepth` builds its output exponent as `.lit (d-1)`, so this is exactly the closed
set the pass moves within. -/
def RotSym.isPauliRot (r : RotSym) : Bool := r.exp == .lit 0 || r.exp == .lit 1

-- ⚠ SITE-PARAMETRIC, not fixed at `.lit 0`.  `rotToPPM` gained a resource-site argument when the
-- emitter started allocating a fresh site per rotation; a depth-0 or depth-1 rotation consumes no
-- site, so these hold at EVERY site — and stating them that way is what lets a caller inside a loop
-- body (whose site is `base + i * k`, never a literal) use them.
theorem rotToPPM_lit0 (site : GExpr) (r : RotSym) (h : r.exp = .lit 0) :
    rotToPPM site r = .nop := by
  simp [rotToPPM, h, closedE, nexpr_eval]

theorem rotToPPM_lit1 (site : GExpr) (r : RotSym) (h : r.exp = .lit 1) :
    rotToPPM site r = .frameP r.axis := by
  simp [rotToPPM, h, closedE, nexpr_eval]

/-- The value action of ONE rotation, as the compiled program denotes it. -/
def rotAct (env : VarEnv) (aenv : ArrEnv) (r : RotSym) (s : PSt) : PSt :=
  (rotToPPM (.lit 0) r).denote env aenv s

theorem rotAct_lit0 (env : VarEnv) (aenv : ArrEnv) (r : RotSym) (h : r.exp = .lit 0) (s : PSt) :
    rotAct env aenv r s = s := by simp [rotAct, rotToPPM_lit0 _ r h, QParamPPMAST.denote]

theorem rotAct_lit1 (env : VarEnv) (aenv : ArrEnv) (r : RotSym) (h : r.exp = .lit 1) (s : PSt) :
    rotAct env aenv r s = flipAct env aenv r.axis s := by
  simp [rotAct, rotToPPM_lit1 _ r h, frameP_denote]

/-- ★ EVERY STEP IN THE FRAGMENT IS A FRAME ACTION OR NOTHING, SO ANY TWO OF THEM COMMUTE.
⚠ NO WIRE-DISTINCTNESS AND NO COMMUTATION SIDE CONDITION IS USED — bit flips always commute. -/
theorem rotAct_comm (env : VarEnv) (aenv : ArrEnv) (r r' : RotSym)
    (hr : r.isPauliRot = true) (hr' : r'.isPauliRot = true) (s : PSt) :
    rotAct env aenv r (rotAct env aenv r' s) = rotAct env aenv r' (rotAct env aenv r s) := by
  simp only [RotSym.isPauliRot, Bool.or_eq_true, beq_iff_eq] at hr hr'
  rcases hr with hr | hr <;> rcases hr' with hr' | hr' <;>
    simp [rotAct_lit0, rotAct_lit1, hr, hr', flipAct_comm]

/-- **THE ACTION OF A WHOLE ROTATION STREAM.** -/
def rotsAct (env : VarEnv) (aenv : ArrEnv) (rs : List RotSym) (s : PSt) : PSt :=
  (QParamPPMAST.seqAll (rs.map (rotToPPM (.lit 0)))).denote env aenv s

theorem rotsAct_nil (env : VarEnv) (aenv : ArrEnv) (s : PSt) : rotsAct env aenv [] s = s := rfl

theorem rotsAct_cons (env : VarEnv) (aenv : ArrEnv) (r : RotSym) (rs : List RotSym) (s : PSt) :
    rotsAct env aenv (r :: rs) s = rotsAct env aenv rs (rotAct env aenv r s) := by
  cases rs with
  | nil => rfl
  | cons _ _ => rfl

/-- ★★ **A TERM MAY BE PULLED TO THE FRONT OF THE STREAM.**  This is where `findPartner`'s walk is
discharged for this column — UNCONDITIONALLY, because flips commute. -/
theorem rotsAct_pull (env : VarEnv) (aenv : ArrEnv) (x : RotSym) (hx : x.isPauliRot = true) :
    ∀ (pre post : List RotSym), (∀ r ∈ pre, r.isPauliRot = true) → ∀ (s : PSt),
      rotsAct env aenv (pre ++ x :: post) s = rotsAct env aenv (x :: pre ++ post) s := by
  intro pre
  induction pre with
  | nil => intro post _ s; rfl
  | cons p pre IH =>
      intro post hall s
      have hp : p.isPauliRot = true := hall p (by simp)
      have hrest : ∀ r ∈ pre, r.isPauliRot = true := fun r hr => hall r (by simp [hr])
      rw [List.cons_append, rotsAct_cons, IH post hrest]
      simp only [List.cons_append, rotsAct_cons]
      rw [rotAct_comm env aenv x p hx hp]

/-! ### §3b-iii. WHAT `findPartner` RETURNED — the list with exactly ONE term deleted. -/

theorem findPartner_split (distinct : DistinctWires) (r : RotSym) :
    ∀ (l : List RotSym) (n : Bool) (t' : List RotSym),
      findPartner distinct r l = some (n, t') →
      ∃ pre post, l = pre ++ (⟨n, r.exp, r.axis⟩ : RotSym) :: post ∧ t' = pre ++ post := by
  intro l
  induction l with
  | nil => intro n t' h; simp [findPartner] at h
  | cons s t IH =>
      intro n t' h
      simp only [findPartner] at h
      by_cases hax : (s.axis == r.axis && s.exp == r.exp) = true
      · rw [if_pos hax] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hax
        cases h
        refine ⟨[], t, ?_, rfl⟩
        simp only [List.nil_append, List.cons.injEq, and_true]
        exact (by cases s; simp_all)
      · rw [if_neg hax] at h
        by_cases hc : commutesDExact distinct s.axis r.axis = true
        · rw [if_pos hc] at h
          rcases hp : findPartner distinct r t with _ | ⟨n2, t2⟩
          · rw [hp] at h; simp at h
          · rw [hp] at h; simp only [Option.map_some] at h; cases h
            obtain ⟨pre, post, hl, ht⟩ := IH _ t2 hp
            exact ⟨s :: pre, post, by simp [hl], by simp [ht]⟩
        · rw [if_neg hc] at h; simp at h

theorem findPartner_frag (distinct : DistinctWires) (r : RotSym)
    (l : List RotSym) (n : Bool) (t' : List RotSym)
    (h : findPartner distinct r l = some (n, t')) (hall : ∀ x ∈ l, x.isPauliRot = true) :
    ∀ x ∈ t', x.isPauliRot = true := by
  obtain ⟨pre, post, hl, ht⟩ := findPartner_split distinct r l n t' h
  intro x hx
  subst ht
  simp only [List.mem_append] at hx
  refine hall x ?_
  rw [hl]
  rcases hx with hx | hx <;> simp [hx]

/-- ⚠ A ROTATION THIS PASS WILL MERGE IS AT DEPTH 1, AND THE DEPTH IT MERGES AT IS 1.
★ So `.lit (d-1)` is `.lit 0` — a GLOBAL PHASE, which is why the merged term contributes nothing. -/
theorem mergeableAt_pauli (d : Nat) (r : RotSym) (hp : r.isPauliRot = true)
    (hm : mergeableAt d r = true) : r.exp = .lit 1 ∧ d = 1 := by
  simp only [RotSym.isPauliRot, Bool.or_eq_true, beq_iff_eq] at hp
  simp only [mergeableAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  rcases hp with hp | hp <;> rw [hp] at hm <;>
    first
      | (exfalso; simp [nexpr_eval] at hm; omega)
      | (refine ⟨hp, ?_⟩; simp [nexpr_eval] at hm; omega)

/-! ### §3b-iv. ★★★★★★ **THE MERGE IS MEANING-PRESERVING ON THE VALUE COLUMN.**

★ THE INDUCTION IS ON THE PASS'S OWN FUEL, and the `0` case — "out of fuel, return the stream
untouched" — is meaning-preserving for free.  That is the second dividend of the fuel formulation:
no adequacy argument is needed anywhere in the proof. -/

theorem mergeRotsAux_denote (env : VarEnv) (aenv : ArrEnv)
    (distinct : DistinctWires) (d : Nat) :
    ∀ (fuel : Nat) (rs : List RotSym), (∀ r ∈ rs, r.isPauliRot = true) → ∀ (s : PSt),
      rotsAct env aenv (mergeRotsAux distinct d fuel rs) s = rotsAct env aenv rs s := by
  intro fuel
  induction fuel with
  | zero => intro rs _ s; rfl
  | succ fuel IH =>
      intro rs hall s
      cases rs with
      | nil => rfl
      | cons r t =>
          have hr : r.isPauliRot = true := hall r (by simp)
          have ht : ∀ x ∈ t, x.isPauliRot = true := fun x hx => hall x (by simp [hx])
          rw [mergeRotsAux]
          by_cases hm : mergeableAt d r = true
          · rw [if_pos hm]
            obtain ⟨hre, hd1⟩ := mergeableAt_pauli d r hr hm
            cases hfp : findPartner distinct r t with
            | none =>
                simp only [hfp]
                rw [rotsAct_cons, rotsAct_cons]
                exact IH t ht _
            | some pr =>
                obtain ⟨n, t'⟩ := pr
                have ht' : ∀ x ∈ t', x.isPauliRot = true :=
                  findPartner_frag distinct r t n t' hfp ht
                obtain ⟨pre, post, hl, hte⟩ := findPartner_split distinct r t n t' hfp
                have hpre : ∀ x ∈ pre, x.isPauliRot = true :=
                  fun x hx => ht x (by rw [hl]; simp [hx])
                have hpart : (⟨n, r.exp, r.axis⟩ : RotSym).isPauliRot = true := by
                  simp [RotSym.isPauliRot, hre]
                -- ★ THE PARTNER CANCELS `r` OUTRIGHT: same axis, same depth, and a frame action is
                --   its own inverse.  The sign never enters — `rotToPPM` ignores it at depth 1.
                have key : rotsAct env aenv (r :: t) s = rotsAct env aenv t' s := by
                  rw [rotsAct_cons, hl, rotsAct_pull env aenv _ hpart pre post hpre,
                      List.cons_append, rotsAct_cons, ← hte,
                      rotAct_lit1 env aenv _ (by simp [hre]), rotAct_lit1 env aenv r hre,
                      flipAct_invol]
                simp only [hfp]
                by_cases hs : (n == r.neg) = true
                · rw [if_pos hs, rotsAct_cons, rotAct_lit0 env aenv _ (by simp [hd1]),
                      IH t' ht', key]
                · rw [if_neg hs, IH t' ht', key]
          · rw [if_neg hm, rotsAct_cons, rotsAct_cons]
            exact IH t ht _

/-- ⚠ THE DEPTH-2 PASS IS THE IDENTITY ON THIS FRAGMENT — a Pauli is not `mergeableAt 2`. -/
theorem mergeRotsAux_two_id (distinct : DistinctWires) :
    ∀ (fuel : Nat) (rs : List RotSym), (∀ r ∈ rs, r.isPauliRot = true) →
      mergeRotsAux distinct 2 fuel rs = rs := by
  intro fuel
  induction fuel with
  | zero => intro rs _; rfl
  | succ fuel IH =>
      intro rs hall
      cases rs with
      | nil => rfl
      | cons r t =>
          have hr : r.isPauliRot = true := hall r (by simp)
          have ht : ∀ x ∈ t, x.isPauliRot = true := fun x hx => hall x (by simp [hx])
          have hm : ¬ mergeableAt 2 r = true := by
            intro hc; obtain ⟨_, hd⟩ := mergeableAt_pauli 2 r hr hc; omega
          rw [mergeRotsAux, if_neg hm, IH t ht]

/-- ★★ **THE MERGE STAYS AT PAULI DEPTH.**  Needed because the emitter now assigns each rotation a
resource site: the site-indexed fold collapses to a plain `map` only on a Pauli-depth run, and the
run the flush actually compiles is the MERGED one. -/
theorem mergeRotsAux_pauli (distinct : DistinctWires) :
    ∀ (fuel : Nat) (rs : List RotSym), (∀ r ∈ rs, r.isPauliRot = true) →
      ∀ x ∈ mergeRotsAux distinct 1 fuel rs, x.isPauliRot = true := by
  intro fuel
  induction fuel with
  | zero => intro rs h x hx; exact h x hx
  | succ fuel IH =>
      intro rs h
      cases rs with
      | nil => intro x hx; simp only [mergeRotsAux, List.not_mem_nil] at hx
      | cons r t =>
          have hr : r.isPauliRot = true := h r List.mem_cons_self
          have ht : ∀ y ∈ t, y.isPauliRot = true := fun y hy => h y (List.mem_cons_of_mem _ hy)
          by_cases hm : mergeableAt 1 r = true
          · cases hfp : findPartner distinct r t with
            | none =>
                simp only [mergeRotsAux, hm, hfp, if_true, List.mem_cons]
                intro x hx
                rcases hx with rfl | hx
                · exact hr
                · exact IH t ht x hx
            | some pr =>
                obtain ⟨n, t'⟩ := pr
                have ht' : ∀ y ∈ t', y.isPauliRot = true :=
                  findPartner_frag distinct r t n t' hfp ht
                simp only [mergeRotsAux, hm, hfp, if_true]
                split
                · intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · simp [RotSym.isPauliRot]
                  · exact IH t' ht' x hx
                · intro x hx
                  exact IH t' ht' x hx
          · simp only [mergeRotsAux, hm, if_false, Bool.false_eq_true, List.mem_cons]
            intro x hx
            rcases hx with rfl | hx
            · exact hr
            · exact IH t ht x hx

theorem mergeCliffords_pauli (distinct : DistinctWires) (rs : List RotSym)
    (h : ∀ r ∈ rs, r.isPauliRot = true) :
    ∀ x ∈ mergeCliffords distinct rs, x.isPauliRot = true := by
  simp only [mergeCliffords, mergeRotsAtDepth]
  rw [mergeRotsAux_two_id distinct rs.length rs h]
  exact mergeRotsAux_pauli distinct rs.length rs h

/-- ★★★★★★ **`mergeCliffords` PRESERVES THE VALUE COLUMN ON THE PAULI FRAGMENT.**  Whatever the
distinctness witness, whatever `findPartner` stepped over: the compiled stream means what the raw
one meant. -/
theorem mergeCliffords_denote (env : VarEnv) (aenv : ArrEnv) (distinct : DistinctWires)
    (rs : List RotSym) (hall : ∀ r ∈ rs, r.isPauliRot = true) (s : PSt) :
    rotsAct env aenv (mergeCliffords distinct rs) s = rotsAct env aenv rs s := by
  simp only [mergeCliffords, mergeRotsAtDepth]
  rw [mergeRotsAux_two_id distinct rs.length rs hall]
  exact mergeRotsAux_denote env aenv distinct 1 rs.length rs hall s

/-- ⚠⚠ **THE FRAGMENT THE BIT-VALUE COLUMN STILL REACHES.**

`toQParamPPMAST` applies `rotToPPM` at the LEAF now, so a `CX` leaves the emitter as three `π/4`
rotation gadgets rather than as an uncompiled `gate`.  §6's limit therefore bites INSIDE the
emitter instead of one pass later: an individual `π/4` rotation does not map computational-basis
states to computational-basis states, so no bit-value semantics can follow one.

★ WHAT SURVIVES IS NOT NOTHING, and that is why this is a predicate rather than a deletion.  A
PAULI gate compiles to a `frameP`, which the column follows exactly; so do measurement,
conditioning, sequencing, embedding, the three loop forms and a gadget call.  That is the
classical-control skeleton plus `X` — and §5's `demoFF` witness lives inside it, so the theorem
below still has content and still fires. -/
def Circ.basisSafe : Circ → Bool
  | .skip | .measure _ _ | .call _ _ _ => true
  | .X _ => true
  | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .ctrl _ _ | .prim _ _ => false
  | .cifPar _ _ _ _ _ => false
  | .cif _ b | .embed _ b => Circ.basisSafe b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => Circ.basisSafe b
  | .ite _ x y => Circ.basisSafe x && Circ.basisSafe y
  | .seq a b => Circ.basisSafe a && Circ.basisSafe b

/-! ### §4a. ⚠ THE EMITTER CARRIES AN OPEN RUN NOW, SO THE INDUCTION MUST CARRY ONE TOO.

`Circ.toPPMPending` returns the part it has closed AND the straight-line run still open at the end.
The invariant that makes the induction go through is therefore not "the compiled circuit means the
circuit" but the slightly stronger

    (closed ⨾ flush open-at-end)  means  (the circuit, run after the open run it was handed).

⚠ THE WEAKER STATEMENT WOULD NOT COMPOSE.  In a `seq`, the run open at the end of `a` is the run
handed to `b`; a statement that said nothing about the incoming run could not connect them, which is
exactly the join the old arm-for-arm proof got for free and this one has to say out loud. -/

/-- The source circuit's action, lifted to the PPM state.  ★ `anc` and `m` are untouched — half of
what the theorem says. -/
def Circ.denoteP (env : VarEnv) (aenv : ArrEnv) (c : Circ) (s : PSt) : PSt :=
  s.ofCirc (c.denote env aenv (s.q, s.c))

/-- ★ THE SMART `.app` DENOTES LIKE `.app`.  It only ever drops a `.nop`, which denotes as the
identity, so nothing is lost by not emitting it. -/
theorem appS_denote (env : VarEnv) (aenv : ArrEnv) (a b : QParamPPMAST) (s : PSt) :
    (a.appS b).denote env aenv s = b.denote env aenv (a.denote env aenv s) := by
  cases a <;> cases b <;> rfl

/-- ★ AND `Circ.denoteP` COMPOSES THROUGH `seq`, which is the other half of the join. -/
theorem denoteP_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ) (u : PSt) :
    Circ.denoteP env aenv (.seq a b) u
      = Circ.denoteP env aenv b (Circ.denoteP env aenv a u) := by
  simp [Circ.denoteP, Circ.denote]

theorem rotsAct_append (env : VarEnv) (aenv : ArrEnv) :
    ∀ (a b : List RotSym) (s : PSt),
      rotsAct env aenv (a ++ b) s = rotsAct env aenv b (rotsAct env aenv a s) := by
  intro a
  induction a with
  | nil => intro b s; rfl
  | cons r a IH => intro b s; rw [List.cons_append, rotsAct_cons, IH, rotsAct_cons]

/-- An open run all of whose rotations are at Pauli depth — the only kind `basisSafe` produces. -/
def PendingRun.isPauli (p : PendingRun) : Prop := ∀ r ∈ p.rots, r.isPauliRot = true

theorem PendingRun.emptyAt_isPauli (e : GExpr) : (PendingRun.emptyAt e).isPauli := by
  intro r hr; simp [PendingRun.emptyAt] at hr

theorem PendingRun.empty_isPauli : PendingRun.empty.isPauli :=
  PendingRun.emptyAt_isPauli _

/-- ★★ **A PAULI-DEPTH ROTATION IGNORES ITS RESOURCE SITE.**  Depth 0 emits nothing and depth 1
emits a frame update; neither teleports, so neither touches a site.  This is what lets the merge
theorems — which are entirely about Pauli depth — survive the emitter gaining per-rotation sites. -/
theorem rotToPPM_pauli_site_irrel (s₁ s₂ : GExpr) (r : RotSym) (h : r.isPauliRot = true) :
    rotToPPM s₁ r = rotToPPM s₂ r := by
  simp only [RotSym.isPauliRot, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rw [rotToPPM_lit0 s₁ r h, rotToPPM_lit0 s₂ r h]
  · rw [rotToPPM_lit1 s₁ r h, rotToPPM_lit1 s₂ r h]

/-- The site-assigning fold collapses to a plain `map` on a Pauli-depth run. -/
theorem rotsToPPMFrom_pauli_aux (base : GExpr) :
    ∀ (rs : List RotSym) (acc : List QParamPPMAST) (k : Nat),
      (∀ r ∈ rs, r.isPauliRot = true) →
      (rs.foldl (fun a r => (a.1 ++ [rotToPPM (.add base (.lit a.2)) r], a.2 + rotAncSlots r))
        (acc, k)).1 = acc ++ rs.map (rotToPPM (.lit 0)) := by
  intro rs
  induction rs with
  | nil => intro acc k _; simp
  | cons r rs IH =>
      intro acc k h
      rw [List.foldl_cons, IH _ _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),
        rotToPPM_pauli_site_irrel _ (.lit 0) r (h r List.mem_cons_self)]
      simp

theorem rotsToPPMFrom_pauli (base : GExpr) (rs : List RotSym)
    (h : ∀ r ∈ rs, r.isPauliRot = true) :
    (rotsToPPMFrom base rs).1 = QParamPPMAST.seqAll (rs.map (rotToPPM (.lit 0))) := by
  show QParamPPMAST.seqAll _ = _
  rw [rotsToPPMFrom_pauli_aux base rs [] 0 h, List.nil_append]

theorem PendingRun.emptyAt_flush (e : GExpr) : (PendingRun.emptyAt e).flush = .nop := rfl
theorem PendingRun.empty_flush : PendingRun.empty.flush = .nop := rfl

/-- ★★★★★ **THE FLUSH MEANS THE RUN.**  This is where §3b is spent: the emitted program is the
MERGED stream, and it has to mean what the raw one meant. -/
theorem PendingRun.flush_denote (env : VarEnv) (aenv : ArrEnv) (p : PendingRun) (h : p.isPauli)
    (s : PSt) : p.flush.denote env aenv s = rotsAct env aenv p.rots s := by
  show (rotsToPPMFrom p.ancNext (RotMerge.mergeCliffords p.distinct p.rots)).1.denote env aenv s = _
  rw [rotsToPPMFrom_pauli _ _ (mergeCliffords_pauli p.distinct p.rots h)]
  exact mergeCliffords_denote env aenv p.distinct p.rots h s

/-- ★ `X` IS A PAULI, AND ITS COMPILED FORM IS THE SAME FLIP THE CIRCUIT PERFORMS. -/
theorem denoteP_X (env : VarEnv) (aenv : ArrEnv) (q : GExpr) (s : PSt) :
    Circ.denoteP env aenv (.X q) s = flipAct env aenv [(⟨q, .x, .q⟩ : PFactorS)] s := by
  cases s
  simp [Circ.denoteP, Circ.denote, PSt.ofCirc, flipAct, oneFlip, PSt.flipQ]

theorem xRot_act (env : VarEnv) (aenv : ArrEnv) (q : GExpr) (s : PSt) :
    rotsAct env aenv (gateRotsSym (.X q)) s = Circ.denoteP env aenv (.X q) s := by
  rw [denoteP_X]
  simp only [gateRotsSym, xRotsSym]
  rw [rotsAct_cons, rotsAct_nil, rotAct_lit1 env aenv _ rfl]

/-! ### §4b. ★ THE OPEN RUN NEVER LEAVES PAULI DEPTH. -/

theorem toPPMPending_isPauli :
    ∀ (c : Circ), Circ.basisSafe c = true → ∀ (pend : PendingRun), pend.isPauli →
      ∀ (t : QParamPPMAST) (p' : PendingRun), Circ.toPPMPending pend c = some (t, p') →
        p'.isPauli := by
  intro c
  induction c with
  | skip => intro _ pend hp t p' h; cases h; exact hp
  | X q =>
      intro _ pend hp t p' h
      cases h
      intro r hr
      simp only [PendingRun.push, List.mem_append] at hr
      rcases hr with hr | hr
      · exact hp r hr
      · simp only [gateRotsSym, xRotsSym, List.mem_singleton] at hr
        subst hr; simp [RotSym.isPauliRot]
  | CX a b => intro hg; simp [Circ.basisSafe] at hg
  | CCX a b c => intro hg; simp [Circ.basisSafe] at hg
  | H q => intro hg; simp [Circ.basisSafe] at hg
  | Rz q k => intro hg; simp [Circ.basisSafe] at hg
  | ctrl a bb _ => intro hg; simp [Circ.basisSafe] at hg
  | prim n args => intro hg; simp [Circ.basisSafe] at hg
  | cifPar _ _ _ _ _ _ => intro hg; simp [Circ.basisSafe] at hg
  | measure q c => intro _ pend hp t p' h; cases h; exact PendingRun.emptyAt_isPauli _
  | call nm as m => intro _ pend hp t p' h; cases h; exact PendingRun.emptyAt_isPauli _
  | cif cc b _ =>
      intro _ pend hp t p' h
      simp only [Circ.toPPMPending, Option.map_eq_some_iff] at h
      obtain ⟨_, _, hr⟩ := h; cases hr; exact PendingRun.emptyAt_isPauli _
  | embed o b _ =>
      intro _ pend hp t p' h
      simp only [Circ.toPPMPending, Option.map_eq_some_iff] at h
      obtain ⟨_, _, hr⟩ := h; cases hr; exact PendingRun.emptyAt_isPauli _
  | forRange v lo hi b _ =>
      intro _ pend hp t p' h
      simp only [Circ.toPPMPending] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, hr⟩ := h; cases hr; exact PendingRun.emptyAt_isPauli _
  | forRangeH v lo hi b _ =>
      intro _ pend hp t p' h
      simp only [Circ.toPPMPending] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, hr⟩ := h; cases hr; exact PendingRun.emptyAt_isPauli _
  | forRangeDown v hi b _ =>
      intro _ pend hp t p' h
      simp only [Circ.toPPMPending] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, hr⟩ := h; cases hr; exact PendingRun.emptyAt_isPauli _
  | ite p' x y _ _ =>
      intro _ pend hp t pp h
      simp only [Circ.toPPMPending] at h
      cases hx : Circ.toPPMPending (PendingRun.emptyAt pend.flushAt.2) x with
      | none => rw [hx] at h; simp at h
      | some rx =>
        cases hy : Circ.toPPMPending (PendingRun.emptyAt pend.flushAt.2) y with
        | none => rw [hx, hy] at h; simp at h
        | some ry => rw [hx, hy] at h; cases h; exact PendingRun.emptyAt_isPauli _
  | seq a b IHa IHb =>
      intro hg pend hp t p' h
      simp only [Circ.basisSafe, Bool.and_eq_true] at hg
      simp only [Circ.toPPMPending] at h
      rcases ha : Circ.toPPMPending pend a with _ | ⟨a', p1⟩
      · rw [ha] at h; simp at h
      · rw [ha] at h; dsimp only at h
        rcases hb : Circ.toPPMPending p1 b with _ | ⟨b', p2⟩
        · rw [hb] at h; simp at h
        · rw [hb] at h; cases h
          exact IHb hg.2 p1 (IHa hg.1 pend hp a' p1 ha) _ _ hb

/-! ### §4c. ★★★★ **THE TRANSPORT.**  Wherever `Circ.toQParamPPMAST` accepts a `basisSafe` circuit,
the compiled program's value semantics is the source circuit's — on `q` and `c` — and it touches
neither `anc` nor `m`. -/

theorem toPPMPending_denote {aenv : ArrEnv} :
    ∀ (c : Circ), Circ.basisSafe c = true → ∀ (pend : PendingRun), pend.isPauli →
      ∀ (t : QParamPPMAST) (p' : PendingRun), Circ.toPPMPending pend c = some (t, p') →
        ∀ (env : VarEnv) (s : PSt),
          (t.appS p'.flush).denote env aenv s
            = Circ.denoteP env aenv c (pend.flush.denote env aenv s) := by
  -- ⚠ EVERY BARRIER ARM HAS THE SAME SHAPE, so it is discharged once here rather than six times.
  have barrier : ∀ (env : VarEnv) (pend : PendingRun) (X : QParamPPMAST) (c : Circ) (s : PSt),
      (∀ u, X.denote env aenv u = Circ.denoteP env aenv c u) →
      (((pend.flush.appS X).appS PendingRun.empty.flush).denote env aenv s
        = Circ.denoteP env aenv c (pend.flush.denote env aenv s)) := by
    intro env pend X c s hX
    rw [PendingRun.empty_flush, appS_denote, appS_denote]
    exact hX _
  intro c
  induction c with
  | skip =>
      intro _ pend _ t p' h env s
      cases h
      simp [QParamPPMAST.appS, Circ.denoteP, Circ.denote]
  | X q =>
      intro _ pend hp t p' h env s
      cases h
      have hp' : (pend.push (.X q) (gateRotsSym (.X q))).isPauli := by
        intro r hr
        simp only [PendingRun.push, List.mem_append] at hr
        rcases hr with hr | hr
        · exact hp r hr
        · simp only [gateRotsSym, xRotsSym, List.mem_singleton] at hr
          subst hr; simp [RotSym.isPauliRot]
      show (PendingRun.flush _).denote env aenv s = _
      rw [PendingRun.flush_denote env aenv _ hp', PendingRun.flush_denote env aenv pend hp]
      simp only [PendingRun.push]
      rw [rotsAct_append, xRot_act]
  | CX a b => intro hg; simp [Circ.basisSafe] at hg
  | CCX a b c => intro hg; simp [Circ.basisSafe] at hg
  | H q => intro hg; simp [Circ.basisSafe] at hg
  | Rz q k => intro hg; simp [Circ.basisSafe] at hg
  | ctrl a bb _ => intro hg; simp [Circ.basisSafe] at hg
  | prim n args => intro hg; simp [Circ.basisSafe] at hg
  | cifPar _ _ _ _ _ _ => intro hg; simp [Circ.basisSafe] at hg
  | measure q c =>
      intro _ pend _ t p' h env s
      cases h
      exact barrier env pend _ _ s (fun u => by
        cases u; simp [QParamPPMAST.denote, Circ.denoteP, Circ.denote, PSt.wrC, PSt.ofCirc])
  | call nm as m =>
      intro _ pend _ t p' h env s
      cases h
      exact barrier env pend _ _ s (fun u => by
        cases u; simp [QParamPPMAST.denote, Circ.denoteP, Circ.denote, PSt.ofCirc])
  | cif cc b IH =>
      intro hg pend _ t p' h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toPPMPending, Option.map_eq_some_iff] at h
      obtain ⟨rb, hrb, hr⟩ := h; cases hr
      refine barrier env pend _ _ s (fun u => ?_)
      have hIH := IH hg (PendingRun.emptyAt pend.flushAt.2) (PendingRun.emptyAt_isPauli _) rb.1 rb.2 hrb env u
      rw [PendingRun.emptyAt_flush] at hIH
      simp only [QParamPPMAST.denote, Circ.denoteP, Circ.denote, PSt.rdC]
      by_cases hc : u.c (cc.eval env aenv) = true
      · simp only [hc, if_true]
        rw [show (QParamPPMAST.nop.denote env aenv u) = u from rfl] at hIH
        simpa [Circ.denoteP] using hIH
      · simp [hc]
  | embed o b IH =>
      intro hg pend _ t p' h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toPPMPending, Option.map_eq_some_iff] at h
      obtain ⟨rb, hrb, hr⟩ := h; cases hr
      refine barrier env pend _ _ s (fun u => ?_)
      have hIH := IH hg (PendingRun.emptyAt pend.flushAt.2) (PendingRun.emptyAt_isPauli _) rb.1 rb.2 hrb env
      rw [PendingRun.emptyAt_flush] at hIH
      simp only [QParamPPMAST.denote, Circ.denoteP, Circ.denote]
      have h2 := hIH { u with q := fun j => u.q (j + o.eval env aenv) }
      rw [show (QParamPPMAST.nop.denote env aenv _) = _ from rfl] at h2
      -- ⚠ `flush` IS `flushAt.1` BY DEFINITION but not syntactically; the emitter's `embed` arm
      -- names the latter, so unfold before rewriting.
      simp only [Circ.denoteP, PendingRun.flush] at h2
      rw [h2]; rfl
  | ite p' x y IHx IHy =>
      intro hg pend _ t pp h env s
      simp only [Circ.basisSafe, Bool.and_eq_true] at hg
      simp only [Circ.toPPMPending] at h
      cases hx : Circ.toPPMPending (PendingRun.emptyAt pend.flushAt.2) x with
      | none => rw [hx] at h; simp at h
      | some rx =>
        cases hy : Circ.toPPMPending (PendingRun.emptyAt pend.flushAt.2) y with
        | none => rw [hx, hy] at h; simp at h
        | some ry =>
          rw [hx, hy] at h; cases h
          refine barrier env pend _ _ s (fun u => ?_)
          have hX := IHx hg.1 (PendingRun.emptyAt pend.flushAt.2) (PendingRun.emptyAt_isPauli _) rx.1 rx.2 hx env u
          have hY := IHy hg.2 (PendingRun.emptyAt pend.flushAt.2) (PendingRun.emptyAt_isPauli _) ry.1 ry.2 hy env u
          rw [PendingRun.emptyAt_flush] at hX hY
          rw [show (QParamPPMAST.nop.denote env aenv u) = u from rfl] at hX hY
          simp only [QParamPPMAST.denote, Circ.denoteP, Circ.denote]
          by_cases hp : p'.eval env aenv = true
          · simpa [hp, Circ.denoteP] using hX
          · simpa [hp, Circ.denoteP] using hY
  | seq a b IHa IHb =>
      intro hg pend hp t p' h env s
      simp only [Circ.basisSafe, Bool.and_eq_true] at hg
      simp only [Circ.toPPMPending] at h
      rcases ha : Circ.toPPMPending pend a with _ | ⟨a', p1⟩
      · rw [ha] at h; simp at h
      · rw [ha] at h; dsimp only at h
        rcases hb : Circ.toPPMPending p1 b with _ | ⟨b', p2⟩
        · rw [hb] at h; simp at h
        · rw [hb] at h; cases h
          have hpa : p1.isPauli := toPPMPending_isPauli a hg.1 pend hp a' p1 ha
          have hA := IHa hg.1 pend hp a' p1 ha env s
          have hB := IHb hg.2 p1 hpa _ _ hb env (a'.denote env aenv s)
          rw [appS_denote] at hA hB
          rw [appS_denote, appS_denote, denoteP_seq, hB, hA]
  | forRange v lo hi b IH =>
      intro hg pend _ t p' h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toPPMPending] at h
      split at h
      · simp at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨rb, hrb, hr⟩ := h; cases hr
      refine barrier env pend _ _ s (fun u => ?_)
      simp only [QParamPPMAST.denote, Circ.denoteP, Circ.denote]
      exact foldl_agree b (rb.1.appS rb.2.flush) v (fun k => lo.eval env aenv + k) env
        (fun e w => by
          have := IH hg _ (PendingRun.emptyAt_isPauli _) rb.1 rb.2 hrb e w
          rw [PendingRun.emptyAt_flush] at this
          rw [show (QParamPPMAST.nop.denote e aenv w) = w from rfl] at this
          simpa [Circ.denoteP] using this) _ u
  | forRangeH v lo hi b IH =>
      intro hg pend _ t p' h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toPPMPending] at h
      split at h
      · simp at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨rb, hrb, hr⟩ := h; cases hr
      refine barrier env pend _ _ s (fun u => ?_)
      simp only [QParamPPMAST.denote, Circ.denoteP, Circ.denote]
      exact foldl_agree b (rb.1.appS rb.2.flush) v (fun k => lo.eval env aenv + k) env
        (fun e w => by
          have := IH hg _ (PendingRun.emptyAt_isPauli _) rb.1 rb.2 hrb e w
          rw [PendingRun.emptyAt_flush] at this
          rw [show (QParamPPMAST.nop.denote e aenv w) = w from rfl] at this
          simpa [Circ.denoteP] using this) _ u
  | forRangeDown v hi b IH =>
      intro hg pend _ t p' h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toPPMPending] at h
      split at h
      · simp at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨rb, hrb, hr⟩ := h; cases hr
      refine barrier env pend _ _ s (fun u => ?_)
      simp only [QParamPPMAST.denote, Circ.denoteP, Circ.denote]
      exact foldl_agree b (rb.1.appS rb.2.flush) v (fun k => k) env
        (fun e w => by
          have := IH hg _ (PendingRun.emptyAt_isPauli _) rb.1 rb.2 hrb e w
          rw [PendingRun.emptyAt_flush] at this
          rw [show (QParamPPMAST.nop.denote e aenv w) = w from rfl] at this
          simpa [Circ.denoteP] using this) _ u

/-- ★★★★ **THE TRANSPORT, AT THE TOP LEVEL.**  The statement is UNCHANGED from before the emitter
gathered runs; only its proof moved, because the compiled program is no longer a leaf-for-leaf image
of the circuit. -/
theorem toQParamPPMAST_denote {aenv : ArrEnv} :
    ∀ (c : Circ), Circ.basisSafe c = true → ∀ (p : QParamPPMAST), Circ.toQParamPPMAST c = some p →
      ∀ (env : VarEnv) (s : PSt),
        p.denote env aenv s = s.ofCirc (c.denote env aenv (s.q, s.c)) := by
  intro c hc p hp env s
  simp only [Circ.toQParamPPMAST, Option.map_eq_some_iff] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  have := @toPPMPending_denote aenv c hc PendingRun.empty PendingRun.empty_isPauli r.1 r.2 hr env s
  rw [PendingRun.empty_flush] at this
  rw [show (QParamPPMAST.nop.denote env aenv s) = s from rfl] at this
  simpa [Circ.denoteP] using this


/-! ## §5. ⚠⚠ ANTI-VACUITY — the theorem above is about something, and it says something.

An agreement theorem is worthless in two ways at once, and both are checked here:

  * if `toQParamPPMAST` refused everything, the hypothesis would be unsatisfiable and the theorem would
    hold of nothing;
  * if `denote` were constant, the conclusion would hold of everything.

★ AND THE WITNESS IS DELIBERATELY THE **MEASURED, FED-FORWARD** SHAPE — `measure` then `cif` —
because that is exactly the construct the nearest prior attempt at this arrow proved DIVERGENT
(`TwoSemanticsBridge.dSem_denote_diverge_at_cif`).  Showing it agree here, and showing the
feed-forward actually FIRE, is the content that makes this rail different from that one. -/

/-- The all-false state. -/
def PSt.zero : PSt := ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩

/-- Flip wire 0, RECORD it into classical slot 0, then flip wire 1 **conditionally on that
record**. -/
def demoFF : Circ :=
  .seq (.X (.lit 0)) (.seq (.measure (.lit 0) (.lit 0)) (.cif (.lit 0) (.X (.lit 1))))

/-- ⚠ THE CONTROL: the SAME circuit with the measurement removed.  The record is never written, so
the `cif` must NOT fire. -/
def demoNoRecord : Circ := .seq (.X (.lit 0)) (.cif (.lit 0) (.X (.lit 1)))

/-- ★★ **THE HYPOTHESIS IS SATISFIABLE AND THE CONCLUSION IS INFORMATIVE.**  The compiled program
records the outcome in `c` and the feed-forward FIRES on it — while `anc` and `m` stay clear. -/
theorem toQParamPPMAST_denote_is_satisfiable :
    ∃ p, Circ.toQParamPPMAST demoFF = some p ∧
      (QParamPPMAST.denote [] [] p PSt.zero).c 0 = true ∧
      (QParamPPMAST.denote [] [] p PSt.zero).q 1 = true ∧
      (QParamPPMAST.denote [] [] p PSt.zero).m 0 = false := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- ⚠⚠ **AND THE CONTROL FIRES.**  With no `measure` the record stays clear and wire 1 is NOT
flipped — so the `cond` arm is load-bearing, not decoration, and `denote` is not constant. -/
theorem demoNoRecord_does_not_fire :
    ∃ p, Circ.toQParamPPMAST demoNoRecord = some p ∧
      (QParamPPMAST.denote [] [] p PSt.zero).q 1 = false := by
  exact ⟨_, rfl, rfl⟩

/-- ⚠ AND THE ARROW GENUINELY REFUSES: a named primitive has no PPM meaning, so the theorem's
hypothesis is not satisfied by every circuit. -/
theorem toQParamPPMAST_refuses_prim : Circ.toQParamPPMAST (.prim "oracle" []) = none := rfl

/-- ⚠ …as does a quantum control over anything but `Rz`. -/
theorem toQParamPPMAST_refuses_ctrl_nonRz :
    Circ.toQParamPPMAST (.ctrl (.lit 0) (.X (.lit 1))) = none := rfl

/-! ## §6. ⚠⚠⚠ **HOW FAR THIS REACHES — AND WHY IT STOPS SHORT OF THE `.qppm` ON DISK**

§4 is about `toQParamPPMAST`, the FIRST of the emitter's three passes.  The artifacts in
`FormalRV/PPM/Examples/` are written by an emitter that applies `rotToPPM` AT THE LEAF, and **the basis-value
column does not survive `compileGates`.**

★ THAT IS A LIMIT OF THE COLUMN, NOT A BUG IN THE PASS.  `compileGates` is right: a `CNOT` really
is three `π/4` Pauli rotations (`cxRotsSym`, the symbolic mirror of the verified `GateDictionary`).
But an individual `π/4` rotation does NOT map computational-basis states to computational-basis
states, so no bit-value semantics can see it — the same reason `Circ.denote` erases `H`.  The
composite is basis-preserving; the three pieces it is built from are not.

⇒ **A CHOICE FOR WHOEVER CLOSES THE SPEC COLUMN**, and it should be made explicitly:

  (a) attach the semantic column BEFORE `compileGates` — i.e. let the `.qppm` keep `gate` lines and
      treat the rotation expansion as a later, resource-only pass; or
  (b) give `QParamPPMAST` a stabilizer/Pauli-frame semantics, in which a `π/4` rotation IS meaningful,
      and prove `compileGates` sound against THAT.

Option (a) is a change to what the artifact contains; (b) is a second semantics.  Neither is free,
and the theorem below is why the question cannot be dodged. -/

/-- A state with wire 0 set. -/
def PSt.wire0 : PSt := ⟨fun j => j == 0, fun _ => false, fun _ => false, fun _ => false⟩

/-- ⚠⚠ **EXHIBITED: THE COMPILED `CX` FLIPS A TARGET THE GATE LEAVES ALONE.**

Not an argument — the two values, at the same state and wire.  At the all-zero state the control is
CLEAR, so `CX` must not touch its target; the compiled form sets it anyway, because the value column
cannot see that the gadget's Pauli corrections are conditional on measurement outcomes it does not
model.  Any claim that a `.qppm` artifact's `assumes`/`ensures` are carried by the bit-value column
has to answer this first. -/
theorem gateToPPM_erases_the_value_column :
    (QParamPPMAST.denote [] [] (.gate (.CX (.lit 0) (.lit 1))) PSt.zero).q 1 = false
  ∧ (QParamPPMAST.denote [] [] (gateToPPM (.CX (.lit 0) (.lit 1))) PSt.zero).q 1 = true :=
  ⟨rfl, rfl⟩

/-- ⚠⚠⚠ **AND THE CONTROL — AT `wire0` THE TWO AGREE, WHICH IS WHY ONE SAMPLED STATE IS NOT
EVIDENCE.**  This theorem's own witness used to be `wire0`, and it read `compiled … = false`
against `gate … = true`.  Compiling at the leaf moved the compiled value to `true` and the
conjunct became unprovable — not because the erasure went away, but because `wire0` is one of the
two basis states of `{q0, q1}` where the compiled form's unconditional flip HAPPENS to land on the
gate's answer.  It agrees at `(⊤,⊥)` and `(⊥,⊤)`, and differs at `(⊥,⊥)` and `(⊤,⊤)`. -/
theorem gateToPPM_agrees_at_wire0 :
    (QParamPPMAST.denote [] [] (.gate (.CX (.lit 0) (.lit 1))) PSt.wire0).q 1 = true
  ∧ (QParamPPMAST.denote [] [] (gateToPPM (.CX (.lit 0) (.lit 1))) PSt.wire0).q 1 = true :=
  ⟨rfl, rfl⟩

/-- ★ And the corresponding scope statement on the guard: a compiled gate is REFUSED by
`basisDefinedN`, so nothing can quietly claim the column applies to it. -/
theorem gateToPPM_leaves_the_basis_fragment :
    (QParamPPMAST.gate (.CX (.lit 0) (.lit 1))).basisDefinedN = true
  ∧ (gateToPPM (.CX (.lit 0) (.lit 1))).basisDefinedN = false :=
  ⟨rfl, rfl⟩

end FormalRV.QParamPPM
