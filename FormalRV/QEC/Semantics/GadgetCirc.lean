/-
  FormalRV.QEC.Semantics.GadgetCirc
  ─────────────────────────────────
  **M2 — THE LOWERED PROGRAM IS A PARAMETRIC AST, AND THE COMPILER IS A FUNCTION.**

  `SupportSplit` made the support extraction a function; what it feeds is still a bare
  conjugation call, not a program.  This module gives the lowering a TARGET LANGUAGE:

      GOp    — prep | cx | cz | cy | meas, over symbolic indices (`IdxExpr`)
      GCirc  — skip | op | seq | forRange v lo hi body     (symbolic loop bounds)

  and a compiler `compileMeas` / `compileProgC` that is a total function, plus a denotation
  `gcDenote` into the conjugation semantics `CliffordGadget`/`MagicTeleport` already verified.

  ## ⚠ WHY THE GATE SET IS NOT `PhysOp`

  `QEC/Circuit/PhysCircuit.lean` offers `prep | cx | meas` — CNOT only.  With no `H`, `S` or `CZ`
  that gate set generates only CNOT circuits, a strict subgroup of the Clifford group, and it
  provably cannot express a mixed-axis logical measurement: an `X`-type ancilla observable spreads
  only `X` under `cx`.  `GOp` therefore adds `cz` and `cy`.  This is the same Z-bias that
  `MixedAxisLoss` found one layer up, in the physical vocabulary this time.

  ## ⚠ WHAT PARAMETRIC DOES AND DOES NOT MEAN HERE

  `GCirc.forRange` carries SYMBOLIC bounds, so the AST's SIZE is independent of the trip count
  (`forRange_size_independent_of_bound`) — the target language is not the bottleneck.  But
  `compileProgC` consumes a `PPMProg`, which is a LIST, and `exactShorPPMFrame` is already
  unrolled at the source.  So the lowered artifact inherits the source's unrolling: making it
  genuinely loop-structured needs a parametric PPM source (the `QECProg` layer), which exists and is
  not connected to Shor.  Said plainly rather than glossed.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.SupportSplit
import FormalRV.QEC.Kernel.Syntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.GC2

open FormalRV.Framework.PauliSem
open FormalRV.Framework.CliffordConj
open FormalRV.QEC
open FormalRV.QEC.Circuit
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Semantics.Enc
open FormalRV.QEC.Semantics.CG
open FormalRV.QEC.Semantics.MT
open FormalRV.QEC.Semantics.SS

/-! ## §1. ★ THE TARGET LANGUAGE. -/

/-- One physical operation over SYMBOLIC qubit indices.  `cz`/`cy` are the couplings `PhysOp`
lacks and a mixed-axis measurement requires. -/
inductive GOp where
  | prep (b : MeasBasis) (q : IdxExpr)
  | cx   (c t : IdxExpr)
  | cz   (a j : IdxExpr)
  | cy   (a j : IdxExpr)
  | meas (b : MeasBasis) (q : IdxExpr)
  deriving Repr, DecidableEq

/-- A parametric physical circuit: sequencing plus a loop with symbolic bounds. -/
inductive GCirc where
  | skip
  | op       (o : GOp)
  | seq      (a b : GCirc)
  | forRange (v : String) (lo hi : IdxExpr) (body : GCirc)
  deriving Repr, DecidableEq

/-- Syntactic size of the AST — the measure that must NOT grow with a loop bound. -/
def gcSize : GCirc → Nat
  | .skip => 1
  | .op _ => 1
  | .seq a b => 1 + gcSize a + gcSize b
  | .forRange _ _ _ b => 1 + gcSize b

/-- **★ THE AST IS PARAMETRIC.**  A loop's size does not depend on its bound: the same syntax
covers every trip count, which is what "parametric program" means. -/
theorem forRange_size_independent_of_bound (v : String) (lo : IdxExpr) (body : GCirc)
    (h₁ h₂ : IdxExpr) :
    gcSize (.forRange v lo h₁ body) = gcSize (.forRange v lo h₂ body) := rfl

/-- ...and it is genuinely smaller than the unrolling it denotes. -/
theorem forRange_beats_unrolling (v : String) (body : GCirc) :
    gcSize (.forRange v (.lit 0) (.var "n") body)
      < gcSize (.seq body (.seq body body)) + gcSize body := by
  simp only [gcSize]
  omega

/-! ## §2. ★ THE DENOTATION — into the verified conjugation semantics. -/

/-- One operation, in the Heisenberg picture.  `prep` and `meas` are the boundary of the gadget
and act trivially on the conjugated observable; the couplings are the verified rules. -/
def opConj (env : String → Nat) : GOp → PauliString → PauliString
  | .prep _ _, p => p
  | .cx c t,   p => cnotConj (c.eval env) (t.eval env) p
  | .cz a j,   p => czConj (a.eval env) (j.eval env) p
  | .cy a j,   p => cyConj (a.eval env) (j.eval env) p
  | .meas _ _, p => p

/-- Iterate a step function over a trip range. -/
def repeatConj (f : Nat → PauliString → PauliString) : Nat → Nat → PauliString → PauliString
  | _, 0,     p => p
  | b, k + 1, p => repeatConj f (b + 1) k (f b p)

/-- **THE DENOTATION.**  Operations are applied in emission order, matching
`xMeasGadgetConj`/`czFold`/`cyFold`. -/
def gcDenote (env : String → Nat) : GCirc → PauliString → PauliString
  | .skip, p => p
  | .op o, p => opConj env o p
  | .seq a b, p => gcDenote env b (gcDenote env a p)
  | .forRange v lo hi body, p =>
      repeatConj (fun i q => gcDenote (upd env v i) body q)
        (lo.eval env) (hi.eval env - lo.eval env) p

/-! ## §3. ★ THE COMPILER. -/

/-- Emit one coupling per index of a support list. -/
def couplings (mk : IdxExpr → IdxExpr → GOp) (a : Nat) : List Nat → GCirc
  | []     => .skip
  | i :: l => .seq (.op (mk (.lit a) (.lit i))) (couplings mk a l)

/-- **★ THE COMPILED MEASUREMENT GADGET**, as a function of the operator: prepare the ancilla in
`|+⟩`, emit `cx` on the X-support, `cz` on the Z-support, `cy` on the overlap, measure `X`. -/
def compileMeas (a : Nat) (l : List Pauli) : GCirc :=
  .seq (.op (.prep MeasBasis.x (.lit a)))
    (.seq (couplings GOp.cx a (xOnly l))
      (.seq (couplings GOp.cz a (zOnly l))
        (.seq (couplings GOp.cy a (yBoth l))
          (.op (.meas MeasBasis.x (.lit a))))))

/-! ## §4. ★★★ M3 — THE DENOTATION IS THE VERIFIED GADGET. -/

theorem couplings_cx (a : Nat) (env : String → Nat) : ∀ (l : List Nat) (p : PauliString),
    gcDenote env (couplings GOp.cx a l) p = xMeasGadgetConj l a p
  | [], _ => rfl
  | i :: l, p => by
      show gcDenote env (couplings GOp.cx a l) (cnotConj a i p) = _
      rw [couplings_cx a env l (cnotConj a i p)]
      rfl

theorem couplings_cz (a : Nat) (env : String → Nat) : ∀ (l : List Nat) (p : PauliString),
    gcDenote env (couplings GOp.cz a l) p = czFold l a p
  | [], _ => rfl
  | i :: l, p => by
      show gcDenote env (couplings GOp.cz a l) (czConj a i p) = _
      rw [couplings_cz a env l (czConj a i p)]
      rfl

theorem couplings_cy (a : Nat) (env : String → Nat) : ∀ (l : List Nat) (p : PauliString),
    gcDenote env (couplings GOp.cy a l) p = cyFold l a p
  | [], _ => rfl
  | i :: l, p => by
      show gcDenote env (couplings GOp.cy a l) (cyConj a i p) = _
      rw [couplings_cy a env l (cyConj a i p)]
      rfl

/-- **★★ THE COMPILED AST DENOTES THE VERIFIED GADGET** — the syntax and the semantics agree, so
every theorem proved about `pauliMeasConj` transfers to the emitted program. -/
theorem compileMeas_denote (a : Nat) (l : List Pauli) (env : String → Nat) (p : PauliString) :
    gcDenote env (compileMeas a l) p = pauliMeasConj (xOnly l) (zOnly l) (yBoth l) a p := by
  show gcDenote env (couplings GOp.cy a (yBoth l))
        (gcDenote env (couplings GOp.cz a (zOnly l))
          (gcDenote env (couplings GOp.cx a (xOnly l)) p)) = _
  rw [couplings_cx, couplings_cz, couplings_cy]
  rfl

/-- **★★★ M3 — THE COMPILED PROGRAM MEASURES THE OPERATOR IT NAMES, ∀ OPERATOR.**

For every Pauli operator `l` on `n` data qubits, the AST `compileMeas n l` — an actual program in
the target language — denotes an observable reading `l` at every data position.  No `decide`, no
enumeration, and no mention of any particular source program. -/
theorem compileMeas_correct (l : List Pauli) (n : Nat) (hn : l.length = n) (env : String → Nat) :
    ∀ j < n, (gcDenote env (compileMeas n l) (ancAt n)).ops.getD j Pauli.I = l.getD j Pauli.I := by
  intro j hj
  rw [compileMeas_denote]
  exact splitSupp_roundtrip l n hn j hj

/-! ## §5. ★ NON-VACUITY. -/

/-- **★ THE COMPILER EMITS A REAL CIRCUIT** — five operations for a single-letter operator, not
`skip`. -/
theorem compileMeas_is_not_skip :
    compileMeas 1 [Pauli.Y] ≠ GCirc.skip
    ∧ gcSize (compileMeas 1 [Pauli.Y]) = 11 := by
  refine ⟨by decide, by decide⟩

/-- **★ AND IT EMITS THE RIGHT COUPLINGS**: a `Y` operator needs a `cy`, which is exactly the gate
`PhysOp` does not have. -/
theorem compileMeas_emits_cy :
    couplings GOp.cy 1 (yBoth [Pauli.Y]) = GCirc.seq (.op (GOp.cy (.lit 1) (.lit 0))) .skip
    ∧ yBoth [Pauli.Y] = [0]
    ∧ xOnly [Pauli.Y] = [] := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★ THE LOOP NODE IS USABLE**: a `forRange` over a symbolic bound denotes the iterated body,
so the target language really can express a parametric program. -/
theorem forRange_denotes (env : String → Nat) (body : GCirc) (p : PauliString) :
    gcDenote env (.forRange "i" (.lit 0) (.lit 2) body) p
      = gcDenote (upd env "i" 1) body (gcDenote (upd env "i" 0) body p) := rfl

/-! ## §5. ★★ THE PROGRAM-LEVEL COMPILER — COMPILES OR REFUSES, NEVER SILENTLY WRONG.

`GCirc` has no conditional node, so it cannot express the ADAPTIVE forms `measureSel` /
`measureSel2`, whose measured axis is chosen at runtime from earlier outcomes.  The compiler
returns `none` for them rather than emitting something plausible — the discipline
`SurgeryFlat.productAxis` violated when it collapsed a mixed product to its head axis. -/

open FormalRV.PPM.Prog in
/-- Compile one statement, or refuse. -/
def compileStmtC (n : Nat) (B : EncBasis) (k : Nat) : PPMStmt → Option GCirc
  | .measure _ P      => some (compileMeas n (encPauli n B (P.toDense k)).ops)
  | .measureSel _ _ _ _ => none
  | .measureSel2 _ _ _ _ _ _ _ => none
  | .frame _          => some .skip
  | .correct _ _ _    => some .skip
  | .correctQ _ _ _   => some .skip
  -- ★ A RECORD COMPILES TO `skip`, and that is EXPRESSIBLE rather than refused.  `c<dst> := p<src>`
  -- names an outcome the `p` register already holds: no physical operation, so a circuit language
  -- with no conditional node loses nothing by emitting nothing.  ⚠ Contrast the `measureSel` arms
  -- above, which return `none` — those DO have runtime content `GCirc` cannot express.
  | .record _ _       => some .skip
  | .useT _           => some .skip
  | .useCCZ _ _ _     => some .skip

open FormalRV.PPM.Prog in
/-- Compile a program, failing on the first statement the target language cannot express. -/
def compileProgC (n : Nat) (B : EncBasis) (k : Nat) : PPMProg → Option GCirc
  | []      => some .skip
  | s :: p  =>
      match compileStmtC n B k s, compileProgC n B k p with
      | some c, some r => some (.seq c r)
      | _,      _      => none

open FormalRV.PPM.Prog in
/-- **★★★ EVERY COMPILED MEASUREMENT MEASURES THE OPERATOR IT NAMES.**  ∀ product, ∀ basis: the
emitted AST's denotation reads back the encoded operator at every data position. -/
theorem compileStmtC_measure_correct {B : EncBasis} {n k : Nat} (hw : B.Wf n k)
    (d : CVar) (P : PauliProduct) (env : String → Nat) :
    ∀ j < n, (gcDenote env (compileMeas n (encPauli n B (P.toDense k)).ops) (ancAt n)).ops.getD
        j Pauli.I = (encPauli n B (P.toDense k)).ops.getD j Pauli.I :=
  compileMeas_correct _ n (encPauli_length hw _) env

open FormalRV.PPM.Prog in
/-- ...and that is exactly what `compileStmtC` emits for a `.measure`. -/
theorem compileStmtC_measure (n : Nat) (B : EncBasis) (k : Nat) (d : CVar) (P : PauliProduct) :
    compileStmtC n B k (.measure d P)
      = some (compileMeas n (encPauli n B (P.toDense k)).ops) := rfl

open FormalRV.PPM.Prog in
/-- **★★ THE ADAPTIVE FORMS ARE REFUSED, NOT MISCOMPILED.**  `GCirc` has no runtime conditional,
so `measureSel`/`measureSel2` return `none` — the honest answer, and a named gap rather than a
silent wrong circuit. -/
theorem adaptive_is_refused (n : Nat) (B : EncBasis) (k : Nat)
    (sel : List CVar) (d : CVar) (Pt Pe : PauliProduct) :
    compileStmtC n B k (.measureSel sel d Pt Pe) = none := rfl

open FormalRV.PPM.Prog in
/-- ...and a program containing one is refused as a whole. -/
theorem prog_with_adaptive_is_refused (n : Nat) (B : EncBasis) (k : Nat)
    (sel : List CVar) (d : CVar) (Pt Pe : PauliProduct) (p : PPMProg) :
    compileProgC n B k (.measureSel sel d Pt Pe :: p) = none := by
  show (match compileStmtC n B k (.measureSel sel d Pt Pe), compileProgC n B k p with
        | some c, some r => some (GCirc.seq c r) | _, _ => none) = none
  rw [adaptive_is_refused]

open FormalRV.PPM.Prog in
/-- **★ AND A NON-ADAPTIVE PROGRAM IS ACCEPTED**, so the refusal is attributable to adaptivity and
not to the compiler refusing everything. -/
theorem nonadaptive_is_accepted (n : Nat) (B : EncBasis) (k : Nat) (d : CVar) (P : PauliProduct) :
    (compileProgC n B k [.measure d P, .useT 0]).isSome = true := by
  show (match compileStmtC n B k (.measure d P),
              (match compileStmtC n B k (.useT 0), compileProgC n B k [] with
               | some c, some r => some (GCirc.seq c r) | _, _ => none) with
        | some c, some r => some (GCirc.seq c r) | _, _ => none).isSome = true
  rfl

/-! ## §6. THE GATE. -/

#verify_clean forRange_size_independent_of_bound
#verify_clean forRange_beats_unrolling
#verify_clean couplings_cx
#verify_clean couplings_cz
#verify_clean couplings_cy
#verify_clean compileMeas_denote
#verify_clean compileMeas_correct
#verify_clean compileMeas_is_not_skip
#verify_clean compileMeas_emits_cy
#verify_clean forRange_denotes
#verify_clean compileStmtC_measure_correct
#verify_clean compileStmtC_measure
#verify_clean adaptive_is_refused
#verify_clean prog_with_adaptive_is_refused
#verify_clean nonadaptive_is_accepted

end FormalRV.QEC.Semantics.GC2
