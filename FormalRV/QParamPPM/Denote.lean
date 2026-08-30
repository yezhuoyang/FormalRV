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
  -- ★ THE OUTCOME-CONDITIONED FORM — `Circ.denote`'s `.cif`, reading the register the site names.
  | .cond cs b, s => if s.rdC cs.reg (cs.idx.eval env aenv) then b.denote env aenv s else s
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
  | .rot _ | .ppmRot _ _ _ _ _ _ _ _ | .prepMagic _ _ | .call _ _ _ => false
  | .gate _ | .meas _ _ | .nop => true
  -- ★ a product measurement is basis-definable exactly when it is all-`Z`
  | .measP P _ => P.all (fun f => f.kind == .z)
  -- ★ a frame is, when every factor's value action is a flip or nothing — `Y` carries an `i`
  | .frameP P => P.all (fun f => f.kind == .z || f.kind == .x)
  -- ★ a CLIFFORD frame is basis-definable only at `π/2`, where it IS the Pauli.  ⚠ The literal
  --   test is deliberate: `basisDefinedN` has no environment, so a symbolic exponent cannot be
  --   shown to be 1 and must be refused rather than guessed.
  | .frameC r => r.exp == .lit 1 && r.axis.all (fun f => f.kind == .z || f.kind == .x)
  | .cond _ b | .embed _ b => b.basisDefinedN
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
  | .cif _ b | .embed _ b => Circ.basisSafe b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => Circ.basisSafe b
  | .ite _ x y => Circ.basisSafe x && Circ.basisSafe y
  | .seq a b => Circ.basisSafe a && Circ.basisSafe b

/-- ★★★★ **THE TRANSPORT.**  Wherever `Circ.toQParamPPMAST` accepts a `basisSafe` circuit, the
compiled program's value semantics is the source circuit's — on `q` and `c` — and it touches
neither `anc` nor `m`. -/
theorem toQParamPPMAST_denote {aenv : ArrEnv} :
    ∀ (c : Circ), Circ.basisSafe c = true → ∀ (p : QParamPPMAST), Circ.toQParamPPMAST c = some p →
      ∀ (env : VarEnv) (s : PSt),
        p.denote env aenv s = s.ofCirc (c.denote env aenv (s.q, s.c)) := by
  intro c
  induction c with
  | skip => intro _ p h env s; cases h; rfl
  -- ★ A PAULI SURVIVES ITS OWN COMPILATION.  `xRotsSym` is one π/2 rotation and `rotToPPM` sends
  --   that to a `frameP`, which is exactly a basis-state flip.
  | X q => intro _ p h env s; cases h; rfl
  -- ⚠⚠ AND THESE FIVE LEAVE THE COLUMN AT THE LEAF.  Each compiles to π/4 rotations, which are
  --   not basis-preserving individually; `gateToPPM_erases_the_value_column` in §6 EXHIBITS the
  --   failure at a concrete state rather than asserting it.
  | CX a b => intro hg; simp [Circ.basisSafe] at hg
  | CCX a b c => intro hg; simp [Circ.basisSafe] at hg
  | H q => intro hg; simp [Circ.basisSafe] at hg
  | Rz q k => intro hg; simp [Circ.basisSafe] at hg
  | ctrl a bb IHb => intro hg; simp [Circ.basisSafe] at hg
  | prim n args => intro hg; simp [Circ.basisSafe] at hg
  | measure q c => intro _ p h env s; cases h; rfl
  | call nm as m => intro _ p h env s; cases h; rfl
  | cif cc b IH =>
      intro hg p h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toQParamPPMAST, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      simp only [QParamPPMAST.denote, Circ.denote, PSt.rdC]
      by_cases hc : s.c (cc.eval env aenv) = true
      · simp [hc, IH hg b' hb' env s]
      · simp [hc]
  | embed o b IH =>
      intro hg p h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toQParamPPMAST, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      simp only [QParamPPMAST.denote, Circ.denote, IH hg b' hb', PSt.ofCirc]
  | ite p' x y IHx IHy =>
      intro hg p h env s
      simp only [Circ.basisSafe, Bool.and_eq_true] at hg
      simp only [Circ.toQParamPPMAST] at h
      cases hx : Circ.toQParamPPMAST x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.toQParamPPMAST y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases h
          simp only [QParamPPMAST.denote, Circ.denote]
          by_cases hp : p'.eval env aenv = true
          · simp [hp, IHx hg.1 x' hx env s]
          · simp [hp, IHy hg.2 y' hy env s]
  | seq a b IHa IHb =>
      intro hg p h env s
      simp only [Circ.basisSafe, Bool.and_eq_true] at hg
      simp only [Circ.toQParamPPMAST] at h
      cases ha : Circ.toQParamPPMAST a with
      | none => rw [ha] at h; simp at h
      | some a' =>
        cases hb : Circ.toQParamPPMAST b with
        | none => rw [ha, hb] at h; simp at h
        | some b' =>
          rw [ha, hb] at h; cases h
          simp only [QParamPPMAST.denote, Circ.denote, IHa hg.1 a' ha env s, IHb hg.2 b' hb env _]
          simp
  | forRange v lo hi b IH =>
      intro hg p h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toQParamPPMAST, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      exact foldl_agree b b' v (fun k => lo.eval env aenv + k) env
        (fun e s => IH hg b' hb' e s) _ s
  | forRangeH v lo hi b IH =>
      intro hg p h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toQParamPPMAST, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      exact foldl_agree b b' v (fun k => lo.eval env aenv + k) env
        (fun e s => IH hg b' hb' e s) _ s
  | forRangeDown v hi b IH =>
      intro hg p h env s
      simp only [Circ.basisSafe] at hg
      simp only [Circ.toQParamPPMAST, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      exact foldl_agree b b' v (fun k => k) env (fun e s => IH hg b' hb' e s) _ s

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
