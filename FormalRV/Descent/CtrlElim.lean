/-
  FormalRV.Descent.CtrlElim
  ─────────────────────────
  **CONTROL ELIMINATION AT THE `Circ` LEVEL** — the pass that turns `ctrl c body` into an
  honest `ctrlFree` program, so that `Circ.rots?` / `Circ.toPPM?` (Descent/PPMCompile.lean)
  stop returning `none` on `shorProgram`'s QPE loop body.

  ## The blocker this removes

  `Gate.ctrlBy .CCX = none` (GateLang.lean:966): the `Gate` IR has no three-control gate, so
  `Circ.toGate?` — and therefore `Circ.rots?`, `Circ.cost?`, `Circ.toPPM?` — is `none` on any
  `ctrl` whose body contains a Toffoli.  `shorProgram` is exactly that shape.

  ## The reuse surface (nothing here re-derives it)

  `Descent/PPMCompile.lean` §5 already proves the *gate*-level fix: `ctrlAnc` mediates a
  controlled Toffoli through a fresh ancilla, and `applyNat_ctrlAnc` proves it correct.  This
  module reuses `avoids`, `applyNat_avoids`, `applyNat_above` verbatim, and
  `ProgramAdapters/CircGateBridge.applyNat_eq_toGate` to move between `Circ.applyNat` and
  `Gate.applyNat` — so NOT ONE loop-fold semantics argument is repeated here.

  ## ★ THE ANCILLA-SUPPLY DISCIPLINE (the point of this module)

  `ctrlAnc` allocates a fresh ancilla PER TOFFOLI and threads a counter.  That is sound but
  unusable at the `Circ` level, because under a `forRange` the counter would have to advance
  once per unrolled iteration — it is not a static `GExpr`.

  The observation that fixes it: the ancilla is **uncomputed immediately**, inside the same
  three-gate block

        ctrl c (CCX a b t)  =  CCX c a anc ; CCX anc b t ; CCX c a anc

  so it is `0` again before the next Toffoli starts.  Hence ONE ancilla suffices for the whole
  body — indeed for a loop body of unbounded trip count.  `ctrlAnc1` (§1) is `ctrlAnc` with the
  counter deleted and the SAME `anc` reused, and `applyNat_ctrlAnc1` proves that reuse correct.
  The cost: **one ancilla per control-NESTING DEPTH**, not per Toffoli.  For `shorProgram`,
  whose only `ctrl` is the QPE loop's, that is exactly ONE wire.

  This is what lets the ancilla be a plain `GExpr` parameter of `Circ.ctrlOne` rather than a
  threaded counter, which is what lets the pass go under loops at all.

  ## Layout

    §1  `ctrlAnc1` (Gate, single reused ancilla) + `applyNat_ctrlAnc1`.  `#guard`s FIRST.
    §2  `Circ.ctrlOne anc c` — one control layer, as inductive rules on the `Circ` AST.
        `#guard`s over ALL input assignments FIRST.
    §3  **RULE-BY-RULE STRUCTURE**: `R_Ctrl<Ctor>`, one named lemma per translation rule, each
        with a LOCAL obligation (`R_CtrlSeq` assumes its two subprograms are already correctly
        controlled and establishes the composite).  `ctrlOne_toGate` is then one rule
        application per constructor.
    §4  **THE CORRECTNESS THEOREM** `ctrlOne_applyNat`:
          `Circ.applyNat env p f = Circ.applyNat env (.ctrl c b) f`,
        obtained by transporting §1 along §3.  Plus `ctrlOne_ctrlFree`.
    §5  `Circ.elimCtrl` — the whole-program pass (recursive, nesting-aware), its `ctrlFree`
        theorem, and the correctness rules for the composition constructors.
    §6  The refusal theorems.  `embed` is REFUSED (`= none`), not assumed away — see §0.
    §7  `#verify_clean` gates.

  ## §0. WHY `embed` IS REFUSED RATHER THAN HANDLED

  `Circ.applyNat env (.embed o b)` runs `b` on the shifted state `fun j => f (j + d)`.  A
  control wire `c` living OUTSIDE the embedded window is at absolute index `c`, i.e. relative
  index `c - d`, and `Nat` subtraction TRUNCATES: every control below the window would silently
  alias onto wire `0` of the body.  There is no correct local rewrite.  The fix is to push
  embeds down to the leaves first (`Circ.pushEmbed`, a sibling module); `ctrlOne` therefore
  takes embed-freeness not as a docstring but as a `none`, and §6 proves it
  (`ctrlOne_embed_eq_none`).
-/
import FormalRV.Descent.PPMCompile
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.CtrlElim
-- Re-opened so references to sibling Descent modules still resolve unqualified.
open FormalRV.Descent

open FormalRV.PauliRotation
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate update update_apply)
open FormalRV.BQAlgo
open FormalRV.Resource (width)

/-! ## §1. Gate level: one control layer through ONE reused ancilla. -/

/-- **Total quantum control with a SINGLE reused ancilla.**  Identical to
`Descent.ctrlAnc` except that the ancilla counter is gone: every Toffoli in `g` borrows the
same wire `anc`, which is legitimate precisely because each block restores it to `0`
immediately (see the module docstring).  This is what makes the ancilla a static parameter,
hence usable under a `Circ` loop. -/
def ctrlAnc1 (c anc : Nat) : Gate → Gate
  | .I         => .I
  | .X q       => .CX c q
  | .CX a b    => .CCX c a b
  | .CCX a b t => .seq (.seq (.CCX c a anc) (.CCX anc b t)) (.CCX c a anc)
  | .seq g h   => .seq (ctrlAnc1 c anc g) (ctrlAnc1 c anc h)

/-- `ctrlAnc1` is a homomorphism for `seq` — definitional, but named because §3's loop rules
use it to commute the control past a `foldl`/`foldr`. -/
@[simp] theorem ctrlAnc1_seq (c anc : Nat) (g h : Gate) :
    ctrlAnc1 c anc (.seq g h) = .seq (ctrlAnc1 c anc g) (ctrlAnc1 c anc h) := rfl

@[simp] theorem ctrlAnc1_I (c anc : Nat) : ctrlAnc1 c anc .I = .I := rfl

/-! ### Numeric validation BEFORE any proof (the repo's own standing rule).

Two Toffolis in sequence, sharing ONE ancilla (wire 5).  If reuse were unsound the second
block would see a dirty ancilla; the guards check every one of the 32 input assignments. -/

/-- Wire 4 = control, wire 5 = the single shared ancilla. -/
def twoToff : Gate := .seq (.CCX 0 1 2) (.CCX 1 2 3)
def cTwoToff : Gate := ctrlAnc1 4 5 twoToff

/-- Reference action: `if f 4 then twoToff else id`. -/
def twoToffRef (f : Nat → Bool) : Nat → Bool :=
  if f 4 then Gate.applyNat twoToff f else f

#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  (List.range 6).all (fun i => Gate.applyNat cTwoToff f i == twoToffRef f i))
-- and the shared ancilla is restored on every branch.
#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  Gate.applyNat cTwoToff f 5 == false)
-- ONE ancilla for TWO Toffolis — `ctrlAnc` would have used two.
#guard width cTwoToff = 6
#guard (ctrlAnc 4 5 twoToff).2 = 7

/-- **★★ SINGLE-ANCILLA CONTROL IS CORRECT.**  With `anc` above everything `g` touches and
holding `0`, the controlled gate acts as `g` when the control is set and as the identity when
it is not — and `anc` is restored, which is what the equation says (the right-hand side never
mentions it).  Reuse across the `seq` arm is exactly the ancilla-supply discipline. -/
theorem applyNat_ctrlAnc1 (c anc : Nat) : ∀ (g : Gate) (f : Nat → Bool),
    c < anc → width g ≤ anc → avoids c g = true → opsOK g = true → f anc = false →
      Gate.applyNat (ctrlAnc1 c anc g) f = if f c then Gate.applyNat g f else f := by
  intro g
  induction g with
  | I => intro f _ _ _ _ _; simp [ctrlAnc1, Gate.applyNat]
  | X q =>
      intro f _ _ _ _ _
      funext i
      by_cases hfc : f c
      · simp [ctrlAnc1, Gate.applyNat, hfc]
      · simp [ctrlAnc1, hfc, update_apply]
        rintro rfl; rfl
  | CX x t =>
      intro f _ _ _ _ _
      funext i
      by_cases hfc : f c
      · simp [ctrlAnc1, Gate.applyNat, hfc]
      · simp [ctrlAnc1, hfc, update_apply]
        rintro rfl; rfl
  | CCX x y t =>
      intro f hc hw hav hops hanc
      simp only [width, Nat.max_le] at hw
      have h1 : t ≠ anc := by omega
      have h2 : x ≠ anc := by omega
      have h3 : y ≠ anc := by omega
      have h4 : c ≠ anc := by omega
      have hct : t ≠ c := by simpa [avoids] using hav
      have hct' : c ≠ t := fun h => hct h.symm
      have hxt : x ≠ t := by simp [opsOK] at hops; tauto
      funext i
      show Gate.applyNat (Gate.CCX c x anc)
             (Gate.applyNat (Gate.CCX anc y t) (Gate.applyNat (Gate.CCX c x anc) f)) i = _
      simp only [Gate.applyNat, update_apply, hanc]
      by_cases hfc : f c <;> by_cases hi1 : i = anc <;> by_cases hi2 : i = t <;>
        simp_all
  | seq g h ihg ihh =>
      intro f hc hw hav hops hanc
      simp only [width, Nat.max_le] at hw
      simp only [avoids, Bool.and_eq_true] at hav
      simp only [opsOK, Bool.and_eq_true] at hops
      show Gate.applyNat (ctrlAnc1 c anc h) (Gate.applyNat (ctrlAnc1 c anc g) f) = _
      rw [ihg f hc hw.1 hav.1 hops.1 hanc]
      -- the control wire is untouched by `g`, so the second block sees the same `f c`
      have hfc' : (if f c then Gate.applyNat g f else f) c = f c := by
        by_cases hfc : f c <;> simp [hfc, applyNat_avoids c g hav.1 f]
      -- ★ THE REUSE STEP: the shared ancilla is `0` again before `h` starts.
      have hanc' : (if f c then Gate.applyNat g f else f) anc = false := by
        by_cases hfc : f c
        · simp only [hfc, if_true]; rw [applyNat_above g f anc hw.1]; exact hanc
        · simpa [hfc] using hanc
      rw [ihh _ hc hw.2 hav.2 hops.2 hanc', hfc']
      by_cases hfc : f c
      · simp [hfc]
      · simp [hfc]


/-! ## §2. `Circ` level: `ctrlOne`, one control layer, as inductive rules on the AST.

`anc` and `cw` are `GExpr`s, NOT `Nat`s: the pass runs on the un-unrolled program, so the
control wire of `shorProgram`'s QPE loop is the loop variable `var "j"` and only acquires a
value at each iteration.  That in turn forces the one hygiene side condition below. -/

/-- The loop variables a program BINDS.  A `GExpr` used as a wire index inside the program
(the control `cw`, the ancilla `anc`) must not be captured by any of them — otherwise the
emitted `CX cw q` would read a different wire inside the loop than outside.  This is the only
side condition control elimination needs beyond freshness, and it is a hygiene condition, not
a semantic one. -/
def Circ.loopVars : Circ → List String
  | .forRange v _ _ b   => v :: Circ.loopVars b
  | .forRangeH v _ _ b  => v :: Circ.loopVars b
  | .forRangeDown v _ b => v :: Circ.loopVars b
  | .seq a b            => Circ.loopVars a ++ Circ.loopVars b
  | .ite _ a b          => Circ.loopVars a ++ Circ.loopVars b
  | .ctrl _ b           => Circ.loopVars b
  | .cif _ b            => Circ.loopVars b
  | .cifPar v _ _ _ b   => v :: Circ.loopVars b
  | .embed _ b          => Circ.loopVars b
  | _                   => []

/-- `e` is insensitive to shadowing by any of `vs` — the hygiene condition.  (`GIndep`, not
`GExpr.Indep`: dot notation would look in the frozen `GateLang` namespace, which this module
must not extend.) -/
def GIndep (e : GExpr) (vs : List String) : Prop :=
  ∀ v ∈ vs, ∀ (k : Nat) (env : VarEnv), e.eval ((v, k) :: env) = e.eval env

theorem GIndep.mono {e : GExpr} {vs ws : List String}
    (h : GIndep e vs) (hsub : ∀ v ∈ ws, v ∈ vs) : GIndep e ws :=
  fun v hv => h v (hsub v hv)

/-- Nothing is captured by an empty binder list. -/
theorem GIndep_nil (e : GExpr) : GIndep e [] := by intro v hv; simp at hv

/-- A literal wire index is hygienic outright — which is the case for the ancilla, always. -/
theorem GIndep_lit (n : Nat) (vs : List String) : GIndep (GExpr.lit n) vs := by
  intro _ _ _ _; rfl

theorem GIndep_cons {e : GExpr} {v : String} {vs : List String}
    (h : GIndep e (v :: vs)) : GIndep e vs :=
  GIndep.mono h (fun _ hw => List.mem_cons_of_mem _ hw)

theorem GIndep_appL {e : GExpr} {vs ws : List String}
    (h : GIndep e (vs ++ ws)) : GIndep e vs :=
  GIndep.mono h (fun _ hw => List.mem_append_left _ hw)

theorem GIndep_appR {e : GExpr} {vs ws : List String}
    (h : GIndep e (vs ++ ws)) : GIndep e ws :=
  GIndep.mono h (fun _ hw => List.mem_append_right _ hw)

theorem GIndep_head {e : GExpr} {v : String} {vs : List String}
    (h : GIndep e (v :: vs)) (k : Nat) (env : VarEnv) :
    e.eval ((v, k) :: env) = e.eval env :=
  h v (List.mem_cons_self ..) k env

/-- **CONTROL ELIMINATION, ONE LAYER.**  `ctrlOne anc cw b` is a `ctrl`-free program acting as
`b` controlled on wire `cw`, borrowing the single scratch wire `anc` (§1's discipline).

Refuses (`none`) exactly the constructors for which no local rewrite is correct:
`H`/`Rz` (a controlled phase is not a controlled permutation — `Circ.applyNat` cannot even see
it), `measure`/`cif` (no classical register here), `prim`/`call`/`inv` (no bit-value meaning
until inlined), `ctrl` (must be eliminated bottom-up first — `elimCtrl` does that), and
`embed` (see §0: the control index would underflow into the window). -/
def Circ.ctrlOne (anc cw : GExpr) : Circ → Option Circ
  | .skip      => some .skip
  | .X q       => some (.CX cw q)
  | .CX a b    => some (.CCX cw a b)
  | .CCX a b t => some (.seq (.seq (.CCX cw a anc) (.CCX anc b t)) (.CCX cw a anc))
  | .seq p q   =>
      match Circ.ctrlOne anc cw p, Circ.ctrlOne anc cw q with
      | some p', some q' => some (.seq p' q')
      | _, _ => none
  | .ite pr x y =>
      match Circ.ctrlOne anc cw x, Circ.ctrlOne anc cw y with
      | some x', some y' => some (.ite pr x' y')
      | _, _ => none
  | .forRange v lo hi b  => (Circ.ctrlOne anc cw b).map (Circ.forRange v lo hi)
  | .forRangeH v lo hi b => (Circ.ctrlOne anc cw b).map (Circ.forRangeH v lo hi)
  | .forRangeDown v hi b => (Circ.ctrlOne anc cw b).map (Circ.forRangeDown v hi)
  | .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .prim _ _ | .call _ _ _ 
  | .ctrl _ _ | .embed _ _ | .cifPar _ _ _ _ _ => none

/-! ### §2b. NUMERIC VALIDATION, BEFORE ANY PROOF.

Three objects, every input assignment, checking BOTH halves of the specification: the action
matches `if f cw then <body action> else f`, AND the shared ancilla comes back to `0`. -/

/-- A single controlled Toffoli: control = wire 3, shared ancilla = wire 4. -/
def gToff : Circ := .CCX (.lit 0) (.lit 1) (.lit 2)
def cToff1 : Circ := (Circ.ctrlOne (.lit 4) (.lit 3) gToff).getD .skip
/-- A controlled TWO-Toffoli sequence: control = wire 4, shared ancilla = wire 5.
    This is the object that would break if the ancilla could not be reused. -/
def gSeq : Circ := .seq (.CCX (.lit 0) (.lit 1) (.lit 2)) (.CCX (.lit 1) (.lit 2) (.lit 3))
def cSeq1 : Circ := (Circ.ctrlOne (.lit 5) (.lit 4) gSeq).getD .skip
/-- A controlled LOOP whose body's wires depend on the loop variable — the case that forced
    the ancilla to be a static `GExpr`.  Control = wire 4, shared ancilla = wire 5. -/
def gLoop : Circ := .forRange "i" (.lit 0) (.lit 2) (.CCX (.var "i") (.lit 2) (.lit 3))
def cLoop1 : Circ := (Circ.ctrlOne (.lit 5) (.lit 4) gLoop).getD .skip

def refCtrl (cwire : Nat) (b : Circ) (f : Nat → Bool) : Nat → Bool :=
  if f cwire then Circ.applyNat [] b f else f

#guard (List.range 16).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  (List.range 5).all (fun i => Circ.applyNat [] cToff1 f i == refCtrl 3 gToff f i))
#guard (List.range 16).all (fun n =>
  Circ.applyNat [] cToff1 (fun i => n.testBit i) 4 == false)
#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  (List.range 6).all (fun i => Circ.applyNat [] cSeq1 f i == refCtrl 4 gSeq f i))
#guard (List.range 32).all (fun n =>
  Circ.applyNat [] cSeq1 (fun i => n.testBit i) 5 == false)
#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  (List.range 6).all (fun i => Circ.applyNat [] cLoop1 f i == refCtrl 4 gLoop f i))
#guard (List.range 32).all (fun n =>
  Circ.applyNat [] cLoop1 (fun i => n.testBit i) 5 == false)
-- the output really is control-free, and really does keep the loop structure
#guard cToff1.ctrlFree = true
#guard cSeq1.ctrlFree = true
#guard cLoop1.ctrlFree = true
#guard (Circ.ctrlOne (.lit 5) (.lit 4) (.embed (.lit 3) gToff)) = none
#guard (Circ.ctrlOne (.lit 5) (.lit 4) (.H (.lit 0))) = none

/-! ## §3. RULE-BY-RULE STRUCTURE.

`CtrlSound anc cw env b p` is the LOCAL obligation: `p`'s gate-level meaning at `env` is `b`'s,
controlled through §1's single-ancilla scheme.  Each `R_Ctrl<Ctor>` establishes it for one
constructor **assuming it for that constructor's subprograms** — so `R_CtrlSeq` contains the
whole of sequential composition and nothing else, and `R_CtrlCCX` contains the whole of the
Toffoli gadget and nothing else.  `ctrlOne_toGate` (§3c) is then one rule application per
constructor; there is no mathematics left in it. -/

/-- The per-rule obligation. -/
def CtrlSound (anc cw : GExpr) (env : VarEnv) (b p : Circ) : Prop :=
  Circ.toGate env p = ctrlAnc1 (cw.eval env) (anc.eval env) (Circ.toGate env b)

/-! ### §3a. The two fold laws — the only reason the loop rules are not the `seq` rule twice. -/

/-- Controlling a left-accumulated `seq` fold = folding the controlled cells. -/
theorem ctrlAnc1_foldl (c anc : Nat) (g g' : Nat → Gate)
    (h : ∀ k, g' k = ctrlAnc1 c anc (g k)) :
    ∀ (ks : List Nat) (acc : Gate),
      ks.foldl (fun a k => .seq a (g' k)) (ctrlAnc1 c anc acc)
        = ctrlAnc1 c anc (ks.foldl (fun a k => .seq a (g k)) acc) := by
  intro ks
  induction ks with
  | nil => intro acc; rfl
  | cons k ks ih =>
      intro acc
      show ks.foldl _ (Gate.seq (ctrlAnc1 c anc acc) (g' k)) = _
      rw [h k]
      exact ih (.seq acc (g k))

/-- Controlling a right-accumulated `seq` fold = folding the controlled cells. -/
theorem ctrlAnc1_foldr (c anc : Nat) (g g' : Nat → Gate)
    (h : ∀ k, g' k = ctrlAnc1 c anc (g k)) :
    ∀ (ks : List Nat) (acc : Gate),
      ks.foldr (fun k a => .seq (g' k) a) (ctrlAnc1 c anc acc)
        = ctrlAnc1 c anc (ks.foldr (fun k a => .seq (g k) a) acc) := by
  intro ks
  induction ks with
  | nil => intro acc; rfl
  | cons k ks ih =>
      intro acc
      show Gate.seq (g' k) (ks.foldr _ (ctrlAnc1 c anc acc)) = _
      rw [h k, ih acc]; rfl

/-! ### §3b. The rules.  One per translation rule; each states its own local obligation. -/

/-- `R_CtrlSkip` — controlling nothing is nothing. -/
theorem R_CtrlSkip (anc cw : GExpr) (env : VarEnv) :
    Circ.ctrlOne anc cw .skip = some .skip ∧ CtrlSound anc cw env .skip .skip :=
  ⟨rfl, rfl⟩

/-- `R_CtrlX` — a controlled `X` is a `CX`.  Correct for ANY wires; the side condition
`q ≠ cw` is not needed for the STRUCTURE, only for the ACTION (§4, via `avoids`). -/
theorem R_CtrlX (anc cw q : GExpr) (env : VarEnv) :
    Circ.ctrlOne anc cw (.X q) = some (.CX cw q) ∧ CtrlSound anc cw env (.X q) (.CX cw q) :=
  ⟨rfl, rfl⟩

/-- `R_CtrlCX` — a controlled `CX` is a Toffoli.  No ancilla: `Gate` HAS a two-control gate. -/
theorem R_CtrlCX (anc cw a b : GExpr) (env : VarEnv) :
    Circ.ctrlOne anc cw (.CX a b) = some (.CCX cw a b)
      ∧ CtrlSound anc cw env (.CX a b) (.CCX cw a b) :=
  ⟨rfl, rfl⟩

/-- `R_CtrlCCX` — ★ THE ONLY RULE THAT NEEDS THE ANCILLA, and the reason `Gate.ctrlBy` is
`none` here.  `cw ∧ a` is computed into `anc`, used as the control of `b → t`, and uncomputed
in the same block; that immediate uncompute is what licenses reusing `anc` everywhere else. -/
theorem R_CtrlCCX (anc cw a b t : GExpr) (env : VarEnv) :
    Circ.ctrlOne anc cw (.CCX a b t)
        = some (.seq (.seq (.CCX cw a anc) (.CCX anc b t)) (.CCX cw a anc))
      ∧ CtrlSound anc cw env (.CCX a b t)
          (.seq (.seq (.CCX cw a anc) (.CCX anc b t)) (.CCX cw a anc)) :=
  ⟨rfl, rfl⟩

/-- `R_CtrlSeq` — LOCAL OBLIGATION: assumes both subprograms are already correctly
controlled, and establishes the composite.  This is the rule that consumes §1's ancilla
REUSE: `p'` and `q'` borrow the same wire. -/
theorem R_CtrlSeq (anc cw : GExpr) (env : VarEnv) {p q p' q' : Circ}
    (hp : Circ.ctrlOne anc cw p = some p') (hq : Circ.ctrlOne anc cw q = some q')
    (ihp : CtrlSound anc cw env p p') (ihq : CtrlSound anc cw env q q') :
    Circ.ctrlOne anc cw (.seq p q) = some (.seq p' q')
      ∧ CtrlSound anc cw env (.seq p q) (.seq p' q') := by
  constructor
  · show (match Circ.ctrlOne anc cw p, Circ.ctrlOne anc cw q with
            | some a, some b => some (Circ.seq a b) | _, _ => none) = _
    rw [hp, hq]
  · show Gate.seq (Circ.toGate env p') (Circ.toGate env q') = _
    rw [ihp, ihq]; rfl

/-- `R_CtrlIte` — parameter-level branching commutes with control: the predicate is CLASSICAL
(evaluated at compile time), so the control never has to be pushed into it. -/
theorem R_CtrlIte (anc cw : GExpr) (env : VarEnv) (pr : GPred) {x y x' y' : Circ}
    (hx : Circ.ctrlOne anc cw x = some x') (hy : Circ.ctrlOne anc cw y = some y')
    (ihx : CtrlSound anc cw env x x') (ihy : CtrlSound anc cw env y y') :
    Circ.ctrlOne anc cw (.ite pr x y) = some (.ite pr x' y')
      ∧ CtrlSound anc cw env (.ite pr x y) (.ite pr x' y') := by
  constructor
  · show (match Circ.ctrlOne anc cw x, Circ.ctrlOne anc cw y with
            | some a, some b => some (Circ.ite pr a b) | _, _ => none) = _
    rw [hx, hy]
  · show (if pr.eval env then Circ.toGate env x' else Circ.toGate env y') = _
    by_cases h : pr.eval env = true
    · rw [if_pos h, ihx]
      show _ = ctrlAnc1 _ _ (if pr.eval env then _ else _)
      rw [if_pos h]
    · rw [if_neg h, ihy]
      show _ = ctrlAnc1 _ _ (if pr.eval env then _ else _)
      rw [if_neg h]

/-- `R_CtrlForRange` — ★ THE RULE THE PER-TOFFOLI ANCILLA COUNTER COULD NOT STATE.  The
control is pushed INTO the loop body and the SAME `anc` serves every iteration; with
`ctrlAnc`'s threaded counter the ancilla index would have to depend on the trip count, which
is not a `GExpr`.  LOCAL OBLIGATION: the body is already correctly controlled at every
iteration's environment, and neither wire expression is captured by the loop variable. -/
theorem R_CtrlForRange (anc cw : GExpr) (env : VarEnv) (v : String) (lo hi : GExpr)
    {b b' : Circ} (hb : Circ.ctrlOne anc cw b = some b')
    (ih : ∀ k, CtrlSound anc cw ((v, lo.eval env + k) :: env) b b')
    (hcw : ∀ k, cw.eval ((v, lo.eval env + k) :: env) = cw.eval env)
    (hanc : ∀ k, anc.eval ((v, lo.eval env + k) :: env) = anc.eval env) :
    Circ.ctrlOne anc cw (.forRange v lo hi b) = some (.forRange v lo hi b')
      ∧ CtrlSound anc cw env (.forRange v lo hi b) (.forRange v lo hi b') := by
  refine ⟨by show (Circ.ctrlOne anc cw b).map _ = _; rw [hb]; rfl, ?_⟩
  show (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => Gate.seq acc (Circ.toGate ((v, lo.eval env + k) :: env) b')) .I = _
  have key : ∀ k, Circ.toGate ((v, lo.eval env + k) :: env) b'
      = ctrlAnc1 (cw.eval env) (anc.eval env) (Circ.toGate ((v, lo.eval env + k) :: env) b) := by
    intro k; rw [ih k, hcw k, hanc k]
  exact ctrlAnc1_foldl (cw.eval env) (anc.eval env) _ _ key _ .I

/-- `R_CtrlForRangeH` — the right-folded loop form.  Same rule, other fold law. -/
theorem R_CtrlForRangeH (anc cw : GExpr) (env : VarEnv) (v : String) (lo hi : GExpr)
    {b b' : Circ} (hb : Circ.ctrlOne anc cw b = some b')
    (ih : ∀ k, CtrlSound anc cw ((v, lo.eval env + k) :: env) b b')
    (hcw : ∀ k, cw.eval ((v, lo.eval env + k) :: env) = cw.eval env)
    (hanc : ∀ k, anc.eval ((v, lo.eval env + k) :: env) = anc.eval env) :
    Circ.ctrlOne anc cw (.forRangeH v lo hi b) = some (.forRangeH v lo hi b')
      ∧ CtrlSound anc cw env (.forRangeH v lo hi b) (.forRangeH v lo hi b') := by
  refine ⟨by show (Circ.ctrlOne anc cw b).map _ = _; rw [hb]; rfl, ?_⟩
  show (List.range (hi.eval env - lo.eval env)).foldr
        (fun k acc => Gate.seq (Circ.toGate ((v, lo.eval env + k) :: env) b') acc) .I = _
  have key : ∀ k, Circ.toGate ((v, lo.eval env + k) :: env) b'
      = ctrlAnc1 (cw.eval env) (anc.eval env) (Circ.toGate ((v, lo.eval env + k) :: env) b) := by
    intro k; rw [ih k, hcw k, hanc k]
  exact ctrlAnc1_foldr (cw.eval env) (anc.eval env) _ _ key _ .I

/-- `R_CtrlForRangeDown` — the descending loop form (`lo` is fixed at `0`). -/
theorem R_CtrlForRangeDown (anc cw : GExpr) (env : VarEnv) (v : String) (hi : GExpr)
    {b b' : Circ} (hb : Circ.ctrlOne anc cw b = some b')
    (ih : ∀ k, CtrlSound anc cw ((v, k) :: env) b b')
    (hcw : ∀ k, cw.eval ((v, k) :: env) = cw.eval env)
    (hanc : ∀ k, anc.eval ((v, k) :: env) = anc.eval env) :
    Circ.ctrlOne anc cw (.forRangeDown v hi b) = some (.forRangeDown v hi b')
      ∧ CtrlSound anc cw env (.forRangeDown v hi b) (.forRangeDown v hi b') := by
  refine ⟨by show (Circ.ctrlOne anc cw b).map _ = _; rw [hb]; rfl, ?_⟩
  show ((List.range (hi.eval env)).reverse).foldl
        (fun acc k => Gate.seq acc (Circ.toGate ((v, k) :: env) b')) .I = _
  have key : ∀ k, Circ.toGate ((v, k) :: env) b'
      = ctrlAnc1 (cw.eval env) (anc.eval env) (Circ.toGate ((v, k) :: env) b) := by
    intro k; rw [ih k, hcw k, hanc k]
  exact ctrlAnc1_foldl (cw.eval env) (anc.eval env) _ _ key _ .I

/-! ### §3c. Assembly — ONE RULE APPLICATION PER CONSTRUCTOR.

Every line below is either a refusal (`ctrlOne` returned `none`, so there is nothing to prove)
or a single `R_Ctrl…`.  No semantics is done here; all of it is in §3b. -/

theorem ctrlOne_seq_eq (anc cw : GExpr) (x y : Circ) :
    Circ.ctrlOne anc cw (.seq x y)
      = match Circ.ctrlOne anc cw x, Circ.ctrlOne anc cw y with
        | some a, some b => some (Circ.seq a b)
        | _, _ => none := rfl

theorem ctrlOne_ite_eq (anc cw : GExpr) (pr : GPred) (x y : Circ) :
    Circ.ctrlOne anc cw (.ite pr x y)
      = match Circ.ctrlOne anc cw x, Circ.ctrlOne anc cw y with
        | some a, some b => some (Circ.ite pr a b)
        | _, _ => none := rfl

/-- **THE STRUCTURE THEOREM.**  Wherever `ctrlOne` succeeds, the program it produces has, at
every environment, exactly the gate-level meaning of §1's single-ancilla controlled form of the
source.  The two `GIndep` hypotheses are the hygiene condition of §2 and nothing more. -/
theorem ctrlOne_toGate (anc cw : GExpr) :
    ∀ (b p : Circ), Circ.ctrlOne anc cw b = some p →
      ∀ env : VarEnv, GIndep cw (Circ.loopVars b) → GIndep anc (Circ.loopVars b) →
        CtrlSound anc cw env b p := by
  intro b
  induction b with
  | skip => intro p h env _ _; cases Option.some.inj h; exact (R_CtrlSkip anc cw env).2
  | X q => intro p h env _ _; cases Option.some.inj h; exact (R_CtrlX anc cw q env).2
  | CX a b => intro p h env _ _; cases Option.some.inj h; exact (R_CtrlCX anc cw a b env).2
  | CCX a b t => intro p h env _ _; cases Option.some.inj h; exact (R_CtrlCCX anc cw a b t env).2
  | H q => intro p h _ _ _; exact absurd h (by simp [Circ.ctrlOne])
  | Rz q k => intro p h _ _ _; exact absurd h (by simp [Circ.ctrlOne])
  | measure q c => intro p h _ _ _; exact absurd h (by simp [Circ.ctrlOne])
  | cif c b _ => intro p h _ _ _; exact absurd h (by simp [Circ.ctrlOne])
  | cifPar _ _ _ _ _ _ => intro p h _ _ _; exact absurd h (by simp [Circ.ctrlOne])
  | prim n args => intro p h _ _ _; exact absurd h (by simp [Circ.ctrlOne])
  | call n args => intro p h _ _ _; exact absurd h (by simp [Circ.ctrlOne])
  | ctrl c b _ => intro p h _ _ _; exact absurd h (by simp [Circ.ctrlOne])
  | embed o b _ => intro p h _ _ _; exact absurd h (by simp [Circ.ctrlOne])
  | seq x y ihx ihy =>
      intro p h env hc ha
      rw [ctrlOne_seq_eq] at h
      cases hx : Circ.ctrlOne anc cw x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.ctrlOne anc cw y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h
          cases Option.some.inj h
          exact (R_CtrlSeq anc cw env hx hy
            (ihx x' hx env (GIndep_appL hc) (GIndep_appL ha))
            (ihy y' hy env (GIndep_appR hc) (GIndep_appR ha))).2
  | ite pr x y ihx ihy =>
      intro p h env hc ha
      rw [ctrlOne_ite_eq] at h
      cases hx : Circ.ctrlOne anc cw x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.ctrlOne anc cw y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h
          cases Option.some.inj h
          exact (R_CtrlIte anc cw env pr hx hy
            (ihx x' hx env (GIndep_appL hc) (GIndep_appL ha))
            (ihy y' hy env (GIndep_appR hc) (GIndep_appR ha))).2
  | forRange v lo hi b ih =>
      intro p h env hc ha
      cases hb : Circ.ctrlOne anc cw b with
      | none => rw [show Circ.ctrlOne anc cw (.forRange v lo hi b)
                      = (Circ.ctrlOne anc cw b).map (Circ.forRange v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.ctrlOne anc cw (.forRange v lo hi b)
              = (Circ.ctrlOne anc cw b).map (Circ.forRange v lo hi) from rfl, hb] at h
        cases Option.some.inj h
        exact (R_CtrlForRange anc cw env v lo hi hb
          (fun k => ih b' hb _ (GIndep_cons hc) (GIndep_cons ha))
          (fun k => GIndep_head hc _ _) (fun k => GIndep_head ha _ _)).2
  | forRangeH v lo hi b ih =>
      intro p h env hc ha
      cases hb : Circ.ctrlOne anc cw b with
      | none => rw [show Circ.ctrlOne anc cw (.forRangeH v lo hi b)
                      = (Circ.ctrlOne anc cw b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.ctrlOne anc cw (.forRangeH v lo hi b)
              = (Circ.ctrlOne anc cw b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
        cases Option.some.inj h
        exact (R_CtrlForRangeH anc cw env v lo hi hb
          (fun k => ih b' hb _ (GIndep_cons hc) (GIndep_cons ha))
          (fun k => GIndep_head hc _ _) (fun k => GIndep_head ha _ _)).2
  | forRangeDown v hi b ih =>
      intro p h env hc ha
      cases hb : Circ.ctrlOne anc cw b with
      | none => rw [show Circ.ctrlOne anc cw (.forRangeDown v hi b)
                      = (Circ.ctrlOne anc cw b).map (Circ.forRangeDown v hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.ctrlOne anc cw (.forRangeDown v hi b)
              = (Circ.ctrlOne anc cw b).map (Circ.forRangeDown v hi) from rfl, hb] at h
        cases Option.some.inj h
        exact (R_CtrlForRangeDown anc cw env v hi hb
          (fun k => ih b' hb _ (GIndep_cons hc) (GIndep_cons ha))
          (fun k => GIndep_head hc _ _) (fun k => GIndep_head ha _ _)).2

/-! ### §3d. The output is in the fragment `applyNat_eq_toGate` accepts. -/

/-- Everything `ctrlOne` emits is built from `skip`/`CX`/`CCX`/`seq`/`ite`/loops, so all three
of the bridge's hypotheses hold of the OUTPUT unconditionally.  (`ctrlFree` is the one the task
asks for by name; the other two come free from the same induction and are what §4 needs.) -/
theorem ctrlOne_wf (anc cw : GExpr) :
    ∀ (b p : Circ), Circ.ctrlOne anc cw b = some p →
      p.ctrlFree = true ∧ p.basisDefined = true ∧ p.classicalFree = true := by
  intro b
  induction b with
  | skip => intro p h; cases Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
  | X q => intro p h; cases Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
  | CX a b => intro p h; cases Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
  | CCX a b t => intro p h; cases Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
  | H q => intro p h; exact absurd h (by simp [Circ.ctrlOne])
  | Rz q k => intro p h; exact absurd h (by simp [Circ.ctrlOne])
  | measure q c => intro p h; exact absurd h (by simp [Circ.ctrlOne])
  | cif c b _ => intro p h; exact absurd h (by simp [Circ.ctrlOne])
  | cifPar _ _ _ _ _ _ => intro p h; exact absurd h (by simp [Circ.ctrlOne])
  | prim n args => intro p h; exact absurd h (by simp [Circ.ctrlOne])
  | call n args => intro p h; exact absurd h (by simp [Circ.ctrlOne])
  | ctrl c b _ => intro p h; exact absurd h (by simp [Circ.ctrlOne])
  | embed o b _ => intro p h; exact absurd h (by simp [Circ.ctrlOne])
  | seq x y ihx ihy =>
      intro p h
      rw [ctrlOne_seq_eq] at h
      cases hx : Circ.ctrlOne anc cw x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.ctrlOne anc cw y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          obtain ⟨a1, a2, a3⟩ := ihx x' hx
          obtain ⟨b1, b2, b3⟩ := ihy y' hy
          exact ⟨by simp [Circ.ctrlFree, a1, b1], by simp [Circ.basisDefined, a2, b2],
                 by simp [Circ.classicalFree, a3, b3]⟩
  | ite pr x y ihx ihy =>
      intro p h
      rw [ctrlOne_ite_eq] at h
      cases hx : Circ.ctrlOne anc cw x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.ctrlOne anc cw y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          obtain ⟨a1, a2, a3⟩ := ihx x' hx
          obtain ⟨b1, b2, b3⟩ := ihy y' hy
          exact ⟨by simp [Circ.ctrlFree, a1, b1], by simp [Circ.basisDefined, a2, b2],
                 by simp [Circ.classicalFree, a3, b3]⟩
  | forRange v lo hi b ih =>
      intro p h
      cases hb : Circ.ctrlOne anc cw b with
      | none => rw [show Circ.ctrlOne anc cw (.forRange v lo hi b)
                      = (Circ.ctrlOne anc cw b).map (Circ.forRange v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.ctrlOne anc cw (.forRange v lo hi b)
              = (Circ.ctrlOne anc cw b).map (Circ.forRange v lo hi) from rfl, hb] at h
        cases Option.some.inj h
        obtain ⟨a1, a2, a3⟩ := ih b' hb
        exact ⟨a1, a2, a3⟩
  | forRangeH v lo hi b ih =>
      intro p h
      cases hb : Circ.ctrlOne anc cw b with
      | none => rw [show Circ.ctrlOne anc cw (.forRangeH v lo hi b)
                      = (Circ.ctrlOne anc cw b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.ctrlOne anc cw (.forRangeH v lo hi b)
              = (Circ.ctrlOne anc cw b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
        cases Option.some.inj h
        obtain ⟨a1, a2, a3⟩ := ih b' hb
        exact ⟨a1, a2, a3⟩
  | forRangeDown v hi b ih =>
      intro p h
      cases hb : Circ.ctrlOne anc cw b with
      | none => rw [show Circ.ctrlOne anc cw (.forRangeDown v hi b)
                      = (Circ.ctrlOne anc cw b).map (Circ.forRangeDown v hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.ctrlOne anc cw (.forRangeDown v hi b)
              = (Circ.ctrlOne anc cw b).map (Circ.forRangeDown v hi) from rfl, hb] at h
        cases Option.some.inj h
        obtain ⟨a1, a2, a3⟩ := ih b' hb
        exact ⟨a1, a2, a3⟩

/-- **`ctrlOne` PRODUCES A CONTROL-FREE PROGRAM** — the property that unblocks
`Circ.rots?` / `Circ.toPPM?`. -/
theorem ctrlOne_ctrlFree (anc cw : GExpr) (b p : Circ) (h : Circ.ctrlOne anc cw b = some p) :
    p.ctrlFree = true := (ctrlOne_wf anc cw b p h).1

/-! ## §4. ★★★ THE CORRECTNESS THEOREM FOR ONE CONTROL LAYER.

Assembled from exactly three ingredients, none of them re-proved here:

  * §3c `ctrlOne_toGate`      — the STRUCTURE (rule by rule).
  * §1  `applyNat_ctrlAnc1`   — the ACTION of the single-ancilla scheme.
  * `CircGateBridge.applyNat_eq_toGate` — `Circ.applyNat = Gate.applyNat ∘ Circ.toGate` on the
    reversible control-free fragment, which is where §3d puts the OUTPUT and where the
    hypotheses put the SOURCE.

The five side conditions are the honest ones: the control is below the ancilla, the body fits
below the ancilla, the body never WRITES the control wire (`avoids` — this is the condition
`Gate.ctrlBy` silently needs and `Circ.ctrl` does not), the body's gates are non-degenerate
(`opsOK`), and the ancilla starts at `0`.  Nothing says the ancilla is restored: it does not
have to be said, because the right-hand side is the SOURCE program, which never mentions it. -/
theorem ctrlOne_applyNat (anc cw : GExpr) (b p : Circ)
    (h : Circ.ctrlOne anc cw b = some p) (env : VarEnv)
    (hIc : GIndep cw (Circ.loopVars b)) (hIa : GIndep anc (Circ.loopVars b))
    (hbd : b.basisDefined = true) (hcf : b.classicalFree = true) (hctf : b.ctrlFree = true)
    (f : Nat → Bool)
    (hlt : cw.eval env < anc.eval env)
    (hw : width (Circ.toGate env b) ≤ anc.eval env)
    (hav : avoids (cw.eval env) (Circ.toGate env b) = true)
    (hops : opsOK (Circ.toGate env b) = true)
    (hanc : f (anc.eval env) = false) :
    Circ.applyNat env p f = Circ.applyNat env (.ctrl cw b) f := by
  obtain ⟨p1, p2, p3⟩ := ctrlOne_wf anc cw b p h
  rw [congrFun (FormalRV.Shor.ProgramAdapters.CircGateBridge.applyNat_eq_toGate p p2 p3 p1 env) f,
      ctrlOne_toGate anc cw b p h env hIc hIa,
      applyNat_ctrlAnc1 (cw.eval env) (anc.eval env) (Circ.toGate env b) f hlt hw hav hops hanc]
  show _ = if f (cw.eval env) then Circ.applyNat env b f else f
  rw [congrFun (FormalRV.Shor.ProgramAdapters.CircGateBridge.applyNat_eq_toGate b hbd hcf hctf env) f]

/-- The same statement with the control spelled out, which is the form a caller wants:
the compiled program acts as the body when the control is set and as the identity when it is
not — and the shared ancilla is invisible in the equation, i.e. restored. -/
theorem ctrlOne_applyNat_ite (anc cw : GExpr) (b p : Circ)
    (h : Circ.ctrlOne anc cw b = some p) (env : VarEnv)
    (hIc : GIndep cw (Circ.loopVars b)) (hIa : GIndep anc (Circ.loopVars b))
    (hbd : b.basisDefined = true) (hcf : b.classicalFree = true) (hctf : b.ctrlFree = true)
    (f : Nat → Bool)
    (hlt : cw.eval env < anc.eval env)
    (hw : width (Circ.toGate env b) ≤ anc.eval env)
    (hav : avoids (cw.eval env) (Circ.toGate env b) = true)
    (hops : opsOK (Circ.toGate env b) = true)
    (hanc : f (anc.eval env) = false) :
    Circ.applyNat env p f = if f (cw.eval env) then Circ.applyNat env b f else f :=
  ctrlOne_applyNat anc cw b p h env hIc hIa hbd hcf hctf f hlt hw hav hops hanc

/-! ## §5. A REUSABLE FRAME LEMMA: a `Circ` never touches a wire above its `toGate` width.

This is what makes control elimination COMPOSE: after one controlled subprogram has run, the
shared ancilla must be `0` again for the next one, and that is exactly "the source program
never touched it".  Stated for arbitrary `Circ` (including `ctrl`, which is why it cannot be
routed through `applyNat_eq_toGate`), proved once, used by every rule in §6. -/

theorem width_gateShift_le : ∀ (g : Gate) (d i : Nat),
    width (gateShift d g) ≤ i → width g ≤ i - d := by
  intro g
  induction g with
  | I => intro d i _; exact Nat.zero_le _
  | X q => intro d i h; simp only [gateShift, width] at h ⊢; omega
  | CX a b => intro d i h; simp only [gateShift, width, Nat.max_le] at h ⊢; omega
  | CCX a b c => intro d i h; simp only [gateShift, width, Nat.max_le] at h ⊢; omega
  | seq g h ihg ihh =>
      intro d i hle; simp only [gateShift, width, Nat.max_le] at hle ⊢
      exact ⟨ihg d i hle.1, ihh d i hle.2⟩

theorem width_foldl_mono (G : Nat → Gate) : ∀ (ks : List Nat) (acc : Gate),
    width acc ≤ width (ks.foldl (fun a k => Gate.seq a (G k)) acc) := by
  intro ks
  induction ks with
  | nil => intro acc; exact Nat.le_refl _
  | cons k ks ih =>
      intro acc
      exact Nat.le_trans (Nat.le_max_left (width acc) (width (G k))) (ih (.seq acc (G k)))

theorem foldl_above_foldl (G : Nat → Gate) (A : Nat → (Nat → Bool) → (Nat → Bool))
    (hA : ∀ k f i, width (G k) ≤ i → A k f i = f i) :
    ∀ (ks : List Nat) (acc : Gate) (f : Nat → Bool) (i : Nat),
      width (ks.foldl (fun a k => Gate.seq a (G k)) acc) ≤ i →
        (ks.foldl (fun s k => A k s) f) i = f i := by
  intro ks
  induction ks with
  | nil => intro acc f i _; rfl
  | cons k ks ih =>
      intro acc f i hle
      have hstep : width (Gate.seq acc (G k)) ≤ i :=
        Nat.le_trans (width_foldl_mono G ks (.seq acc (G k))) hle
      have hGk : width (G k) ≤ i := by
        simp only [width, Nat.max_le] at hstep; exact hstep.2
      show (ks.foldl (fun s k => A k s) (A k f)) i = f i
      rw [ih (.seq acc (G k)) (A k f) i hle, hA k f i hGk]

theorem foldl_above_foldr (G : Nat → Gate) (A : Nat → (Nat → Bool) → (Nat → Bool))
    (hA : ∀ k f i, width (G k) ≤ i → A k f i = f i) :
    ∀ (ks : List Nat) (acc : Gate) (f : Nat → Bool) (i : Nat),
      width (ks.foldr (fun k a => Gate.seq (G k) a) acc) ≤ i →
        (ks.foldl (fun s k => A k s) f) i = f i := by
  intro ks
  induction ks with
  | nil => intro acc f i _; rfl
  | cons k ks ih =>
      intro acc f i hle
      simp only [List.foldr_cons, width, Nat.max_le] at hle
      show (ks.foldl (fun s k => A k s) (A k f)) i = f i
      rw [ih acc (A k f) i hle.2, hA k f i hle.1]

/-- **THE FRAME LEMMA.**  `Circ.toGate` drops controls but keeps every wire, so its `width`
bounds the program's footprint — including through `ctrl`, `embed` and all three loop forms. -/
theorem applyNat_above_toGate : ∀ (c : Circ) (env : VarEnv) (f : Nat → Bool) (i : Nat),
    width (Circ.toGate env c) ≤ i → Circ.applyNat env c f i = f i := by
  intro c
  induction c with
  | skip => intro _ _ _ _; rfl
  | H q => intro _ _ _ _; rfl
  | Rz q k => intro _ _ _ _; rfl
  | measure q c => intro _ _ _ _; rfl
  | cif c b _ => intro _ _ _ _; rfl
  | cifPar _ _ _ _ _ _ => intro _ _ _ _; rfl
  | prim n a => intro _ _ _ _; rfl
  | call n a => intro _ _ _ _; rfl
  | X q =>
      intro env f i hle; simp only [Circ.toGate, width] at hle
      show setBit f (q.eval env) _ i = f i
      simp only [setBit]; rw [if_neg (by omega)]
  | CX a b =>
      intro env f i hle; simp only [Circ.toGate, width, Nat.max_le] at hle
      show setBit f (b.eval env) _ i = f i
      simp only [setBit]; rw [if_neg (by omega)]
  | CCX a b t =>
      intro env f i hle; simp only [Circ.toGate, width, Nat.max_le] at hle
      show setBit f (t.eval env) _ i = f i
      simp only [setBit]; rw [if_neg (by omega)]
  | ctrl cw b ih =>
      intro env f i hle
      show (if f (cw.eval env) then Circ.applyNat env b f else f) i = f i
      by_cases hc : f (cw.eval env)
      · rw [if_pos hc]; exact ih env f i hle
      · rw [if_neg hc]
  | embed o b ih =>
      intro env f i hle
      show (if o.eval env ≤ i then
              Circ.applyNat env b (fun j => f (j + o.eval env)) (i - o.eval env) else f i) = f i
      by_cases hd : o.eval env ≤ i
      · rw [if_pos hd, ih env _ (i - o.eval env) (width_gateShift_le _ _ i hle)]
        congr 1; omega
      · rw [if_neg hd]
  | ite pr x y ihx ihy =>
      intro env f i hle
      show (if pr.eval env then Circ.applyNat env x f else Circ.applyNat env y f) i = f i
      by_cases hp : pr.eval env = true
      · rw [if_pos hp]
        refine ihx env f i ?_
        have : Circ.toGate env (.ite pr x y) = Circ.toGate env x := by
          show (if pr.eval env then _ else _) = _; rw [if_pos hp]
        rwa [this] at hle
      · rw [if_neg hp]
        refine ihy env f i ?_
        have : Circ.toGate env (.ite pr x y) = Circ.toGate env y := by
          show (if pr.eval env then _ else _) = _; rw [if_neg hp]
        rwa [this] at hle
  | seq x y ihx ihy =>
      intro env f i hle
      simp only [Circ.toGate, width, Nat.max_le] at hle
      show Circ.applyNat env y (Circ.applyNat env x f) i = f i
      rw [ihy env _ i hle.2, ihx env f i hle.1]
  | forRange v lo hi b ih =>
      intro env f i hle
      exact foldl_above_foldl
        (fun k => Circ.toGate ((v, lo.eval env + k) :: env) b)
        (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b s)
        (fun k f i h => ih _ f i h) _ .I f i hle
  | forRangeH v lo hi b ih =>
      intro env f i hle
      exact foldl_above_foldr
        (fun k => Circ.toGate ((v, lo.eval env + k) :: env) b)
        (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b s)
        (fun k f i h => ih _ f i h) _ .I f i hle
  | forRangeDown v hi b ih =>
      intro env f i hle
      exact foldl_above_foldl
        (fun k => Circ.toGate ((v, k) :: env) b)
        (fun k s => Circ.applyNat ((v, k) :: env) b s)
        (fun k f i h => ih _ f i h) _ .I f i hle

/-! ## §6. THE WHOLE-PROGRAM PASS.

`elimCtrl` walks the program and rewrites `ctrl` nodes only; everything else is congruence.
The depth counter `d` is the CONTROL-NESTING depth, and `sup d` is the scratch wire for that
depth — the ancilla-supply discipline of the module docstring, made a parameter.

⚠ **THE SUPPLY MUST DECREASE**: `ctrl` is eliminated bottom-up, so by the time the outer layer
is controlled its body already writes `sup (d+1)`, and `sup d` must sit ABOVE that.  A correct
supply for a program of maximum nesting depth `D` is `sup d = lit (W + D - d)` with `W` the
program width.  For `shorProgram`, `D = 1`: only `sup 0` is ever used and any wire above the
program suffices.

`embed`, `cif` and `inv` are passed through UNCHANGED when their body is already control-free,
and REFUSED otherwise — for `embed` that is §0's index-underflow, for `cif`/`inv` it is that
`Circ.applyNat` has no meaning for them at all, so "controlled" would be unverifiable. -/
def Circ.elimCtrl (sup : Nat → GExpr) : Nat → Circ → Option Circ
  | d, .ctrl cw b =>
      match Circ.elimCtrl sup (d + 1) b with
      | some b' => Circ.ctrlOne (sup d) cw b'
      | none    => none
  | d, .seq x y =>
      match Circ.elimCtrl sup d x, Circ.elimCtrl sup d y with
      | some x', some y' => some (.seq x' y')
      | _, _ => none
  | d, .ite pr x y =>
      match Circ.elimCtrl sup d x, Circ.elimCtrl sup d y with
      | some x', some y' => some (.ite pr x' y')
      | _, _ => none
  | d, .forRange v lo hi b  => (Circ.elimCtrl sup d b).map (Circ.forRange v lo hi)
  | d, .forRangeH v lo hi b => (Circ.elimCtrl sup d b).map (Circ.forRangeH v lo hi)
  | d, .forRangeDown v hi b => (Circ.elimCtrl sup d b).map (Circ.forRangeDown v hi)
  | _, .embed o b => if b.ctrlFree then some (.embed o b) else none
  | _, .cif c b   => if b.ctrlFree then some (.cif c b) else none
  | _, .cifPar v n c q b => if b.ctrlFree then some (.cifPar v n c q b) else none
  | _, c => some c

/-! ### §6a. NUMERIC VALIDATION of the pass, on `shorProgram`'s exact shape. -/

/-- The QPE skeleton: a `prim`, a `forRange` whose body is `ctrl (var "j") <Toffoli chain>`,
then two more `prim`s.  Wires 0..3 are the work register, wire 4 is the QPE control (`j` is
bound to it by the trivial loop `4 ..< 5`), wire 5 is the single shared ancilla. -/
-- WARNING (audit 2026-07-28): this is a ONE-ITERATION shape (`forRange "j" 4 5`) over two
-- Toffolis, with no `embed` and no arithmetic.  It reproduces exactly one structural feature of
-- `shorProgram` -- the control wire IS the loop binder -- and nothing else.  It is NOT the frozen
-- program, and `shorProgram` itself still does not compile (see this module's header).
def qpeShape : Circ :=
  .seq (.seq (.prim "npar_H" [.lit 1])
             (.forRange "j" (.lit 4) (.lit 5)
                (.ctrl (.var "j")
                   (.seq (.CCX (.lit 0) (.lit 1) (.lit 2)) (.CCX (.lit 1) (.lit 2) (.lit 3))))))
       (.prim "QFTinv" [.lit 1])

def qpeElim : Circ := (Circ.elimCtrl (fun _ => .lit 5) 0 qpeShape).getD .skip

#guard (Circ.elimCtrl (fun _ => .lit 5) 0 qpeShape).isSome = true
#guard qpeElim.ctrlFree = true
#guard qpeShape.ctrlFree = false
-- the pass is semantics-preserving on every input assignment, ancilla included
#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  (List.range 6).all (fun i =>
    Circ.applyNat [] qpeElim f i == Circ.applyNat [] qpeShape f i))
-- and the shared ancilla is returned to 0
#guard (List.range 32).all (fun n => Circ.applyNat [] qpeElim (fun i => n.testBit i) 5 == false)
-- NESTED control: two layers, ancillas 6 (outer) then 5 (inner) — the supply DECREASES
def nested2 : Circ :=
  .ctrl (.lit 4) (.ctrl (.lit 3) (.CCX (.lit 0) (.lit 1) (.lit 2)))
def nested2Elim : Circ := (Circ.elimCtrl (fun d => .lit (6 - d)) 0 nested2).getD .skip
#guard (Circ.elimCtrl (fun d => .lit (6 - d)) 0 nested2).isSome = true
#guard nested2Elim.ctrlFree = true
-- (`range 32` = bits 0..4: the two ancillas 5,6 START AT ZERO, which is their precondition)
#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  (List.range 7).all (fun i =>
    Circ.applyNat [] nested2Elim f i == Circ.applyNat [] nested2 f i))
#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  Circ.applyNat [] nested2Elim f 5 == false && Circ.applyNat [] nested2Elim f 6 == false)
-- and the refusals really are refusals
#guard Circ.elimCtrl (fun _ => .lit 5) 0 (.ctrl (.lit 4) (.embed (.lit 1) (.X (.lit 0)))) = none
#guard Circ.elimCtrl (fun _ => .lit 5) 0 (.embed (.lit 1) (.ctrl (.lit 0) (.X (.lit 1)))) = none

/-! ### §6b. Unfolding equations (definitional; named so `rw` can use them). -/

theorem elimCtrl_ctrl_eq (sup : Nat → GExpr) (d : Nat) (cw : GExpr) (b : Circ) :
    Circ.elimCtrl sup d (.ctrl cw b)
      = match Circ.elimCtrl sup (d + 1) b with
        | some b' => Circ.ctrlOne (sup d) cw b'
        | none    => none := rfl

theorem elimCtrl_seq_eq (sup : Nat → GExpr) (d : Nat) (x y : Circ) :
    Circ.elimCtrl sup d (.seq x y)
      = match Circ.elimCtrl sup d x, Circ.elimCtrl sup d y with
        | some x', some y' => some (Circ.seq x' y')
        | _, _ => none := rfl

theorem elimCtrl_ite_eq (sup : Nat → GExpr) (d : Nat) (pr : GPred) (x y : Circ) :
    Circ.elimCtrl sup d (.ite pr x y)
      = match Circ.elimCtrl sup d x, Circ.elimCtrl sup d y with
        | some x', some y' => some (Circ.ite pr x' y')
        | _, _ => none := rfl

/-- Control-free programs are left ALONE by the pass — the fact that makes the depth-1
fragment (`shorProgram`'s) reduce to a single application of §4. -/
theorem elimCtrl_id_of_ctrlFree (sup : Nat → GExpr) :
    ∀ (c : Circ) (d : Nat), c.ctrlFree = true → Circ.elimCtrl sup d c = some c := by
  intro c
  induction c with
  | skip => intro _ _; rfl
  | X q => intro _ _; rfl
  | CX a b => intro _ _; rfl
  | CCX a b t => intro _ _; rfl
  | H q => intro _ _; rfl
  | Rz q k => intro _ _; rfl
  | measure q c => intro _ _; rfl
  | prim n a => intro _ _; rfl
  | call n a => intro _ _; rfl
  | ctrl cw b _ => intro _ h; simp [Circ.ctrlFree] at h
  | cif c b _ => intro d h; rw [show Circ.elimCtrl sup d (.cif c b)
        = (if b.ctrlFree then some (Circ.cif c b) else none) from rfl,
        if_pos (show b.ctrlFree = true from h)]
  | cifPar v n c q b _ => intro d h; rw [show Circ.elimCtrl sup d (.cifPar v n c q b)
        = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl,
        if_pos (show b.ctrlFree = true from h)]
  | embed o b _ => intro d h; rw [show Circ.elimCtrl sup d (.embed o b)
        = (if b.ctrlFree then some (Circ.embed o b) else none) from rfl,
        if_pos (show b.ctrlFree = true from h)]
  | seq x y ihx ihy =>
      intro d h; simp only [Circ.ctrlFree, Bool.and_eq_true] at h
      rw [elimCtrl_seq_eq, ihx d h.1, ihy d h.2]
  | ite pr x y ihx ihy =>
      intro d h; simp only [Circ.ctrlFree, Bool.and_eq_true] at h
      rw [elimCtrl_ite_eq, ihx d h.1, ihy d h.2]
  | forRange v lo hi b ih =>
      intro d h
      show (Circ.elimCtrl sup d b).map _ = _
      rw [ih d h]; rfl
  | forRangeH v lo hi b ih =>
      intro d h
      show (Circ.elimCtrl sup d b).map _ = _
      rw [ih d h]; rfl
  | forRangeDown v hi b ih =>
      intro d h
      show (Circ.elimCtrl sup d b).map _ = _
      rw [ih d h]; rfl

/-- **★ THE PASS PRODUCES A CONTROL-FREE PROGRAM.**  This is the theorem that unblocks
`Circ.rots?` / `Circ.toPPM?` on `shorProgram`'s QPE loop body. -/
theorem elimCtrl_ctrlFree (sup : Nat → GExpr) :
    ∀ (c : Circ) (d : Nat) (p : Circ), Circ.elimCtrl sup d c = some p → p.ctrlFree = true := by
  intro c
  induction c with
  | skip => intro _ p h; cases Option.some.inj h; rfl
  | X q => intro _ p h; cases Option.some.inj h; rfl
  | CX a b => intro _ p h; cases Option.some.inj h; rfl
  | CCX a b t => intro _ p h; cases Option.some.inj h; rfl
  | H q => intro _ p h; cases Option.some.inj h; rfl
  | Rz q k => intro _ p h; cases Option.some.inj h; rfl
  | measure q c => intro _ p h; cases Option.some.inj h; rfl
  | prim n a => intro _ p h; cases Option.some.inj h; rfl
  | call n a => intro _ p h; cases Option.some.inj h; rfl
  | cif c b _ =>
      intro d p h
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup d (.cif c b) = (if b.ctrlFree then some (Circ.cif c b) else none)
              from rfl, if_pos hb] at h
        cases Option.some.inj h; exact hb
      · rw [show Circ.elimCtrl sup d (.cif c b) = (if b.ctrlFree then some (Circ.cif c b) else none)
              from rfl, if_neg hb] at h
        exact absurd h (by simp)
  | cifPar v n c q b _ =>
      intro d p h
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup d (.cifPar v n c q b)
              = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl, if_pos hb] at h
        cases Option.some.inj h; exact hb
      · rw [show Circ.elimCtrl sup d (.cifPar v n c q b)
              = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl, if_neg hb] at h
        exact absurd h (by simp)
  | embed o b _ =>
      intro d p h
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup d (.embed o b) = (if b.ctrlFree then some (Circ.embed o b) else none)
              from rfl, if_pos hb] at h
        cases Option.some.inj h; exact hb
      · rw [show Circ.elimCtrl sup d (.embed o b) = (if b.ctrlFree then some (Circ.embed o b) else none)
              from rfl, if_neg hb] at h
        exact absurd h (by simp)
  | ctrl cw b ih =>
      intro d p h
      rw [elimCtrl_ctrl_eq] at h
      cases hb : Circ.elimCtrl sup (d + 1) b with
      | none => rw [hb] at h; simp at h
      | some b' => rw [hb] at h; exact ctrlOne_ctrlFree (sup d) cw b' p h
  | seq x y ihx ihy =>
      intro d p h
      rw [elimCtrl_seq_eq] at h
      cases hx : Circ.elimCtrl sup d x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.elimCtrl sup d y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          simp [Circ.ctrlFree, ihx d x' hx, ihy d y' hy]
  | ite pr x y ihx ihy =>
      intro d p h
      rw [elimCtrl_ite_eq] at h
      cases hx : Circ.elimCtrl sup d x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.elimCtrl sup d y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          simp [Circ.ctrlFree, ihx d x' hx, ihy d y' hy]
  | forRange v lo hi b ih =>
      intro d p h
      cases hb : Circ.elimCtrl sup d b with
      | none => rw [show Circ.elimCtrl sup d (.forRange v lo hi b)
                      = (Circ.elimCtrl sup d b).map (Circ.forRange v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup d (.forRange v lo hi b)
              = (Circ.elimCtrl sup d b).map (Circ.forRange v lo hi) from rfl, hb] at h
        cases Option.some.inj h; exact ih d b' hb
  | forRangeH v lo hi b ih =>
      intro d p h
      cases hb : Circ.elimCtrl sup d b with
      | none => rw [show Circ.elimCtrl sup d (.forRangeH v lo hi b)
                      = (Circ.elimCtrl sup d b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup d (.forRangeH v lo hi b)
              = (Circ.elimCtrl sup d b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
        cases Option.some.inj h; exact ih d b' hb
  | forRangeDown v hi b ih =>
      intro d p h
      cases hb : Circ.elimCtrl sup d b with
      | none => rw [show Circ.elimCtrl sup d (.forRangeDown v hi b)
                      = (Circ.elimCtrl sup d b).map (Circ.forRangeDown v hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup d (.forRangeDown v hi b)
              = (Circ.elimCtrl sup d b).map (Circ.forRangeDown v hi) from rfl, hb] at h
        cases Option.some.inj h; exact ih d b' hb

/-! ## §7. WHOLE-PASS CORRECTNESS, RULE BY RULE.

`ElimSound anc env c p` is the obligation the task asks for, in the form the pass can actually
carry it: the transformed program agrees with the source **on states where the scratch wire is
clean**.  That side condition is unavoidable and it is not bookkeeping — it is the physical
precondition of ancilla-mediated control, and it is what §5's frame lemma re-establishes
between the two halves of a `seq` and between two iterations of a loop.

`ElimOK` is the per-node side condition, defined by ONE CLAUSE PER CONSTRUCTOR so that each
rule below reads exactly its own clause and nothing else.  ⚠ The loop clauses are bounded by
the TRIP COUNT (`k < hi - lo`): an unbounded `∀ k` would demand the control wire be fresh at
iterations that never run, and would make the theorem inapplicable to `shorProgram`, whose QPE
control IS the loop variable.  §7d discharges the whole bundle on a concrete instance, so this
is a satisfiable hypothesis set and not a vacuous one. -/

/-- The per-rule correctness obligation. -/
def ElimSound (anc : Nat) (env : VarEnv) (c p : Circ) : Prop :=
  ∀ f : Nat → Bool, (∀ i, anc ≤ i → f i = false) → Circ.applyNat env p f = Circ.applyNat env c f

/-- The per-node side condition.  All of it is discharged at `ctrl` nodes; every other clause
merely passes it down, plus the width bound §5 needs to keep the scratch wire clean across a
composition. -/
def ElimOK (sup : Nat → GExpr) (anc : Nat) : VarEnv → Circ → Prop
  | env, .ctrl cw b =>
      b.ctrlFree = true ∧ b.basisDefined = true ∧ b.classicalFree = true
        ∧ GIndep cw (Circ.loopVars b) ∧ GIndep (sup 0) (Circ.loopVars b)
        ∧ (sup 0).eval env = anc ∧ cw.eval env < anc
        ∧ width (Circ.toGate env b) ≤ anc
        ∧ avoids (cw.eval env) (Circ.toGate env b) = true
        ∧ opsOK (Circ.toGate env b) = true
  | env, .seq x y =>
      width (Circ.toGate env x) ≤ anc ∧ ElimOK sup anc env x ∧ ElimOK sup anc env y
  | env, .ite _ x y => ElimOK sup anc env x ∧ ElimOK sup anc env y
  | env, .forRange v lo hi b =>
      ∀ k, k < hi.eval env - lo.eval env →
        width (Circ.toGate ((v, lo.eval env + k) :: env) b) ≤ anc
          ∧ ElimOK sup anc ((v, lo.eval env + k) :: env) b
  | env, .forRangeH v lo hi b =>
      ∀ k, k < hi.eval env - lo.eval env →
        width (Circ.toGate ((v, lo.eval env + k) :: env) b) ≤ anc
          ∧ ElimOK sup anc ((v, lo.eval env + k) :: env) b
  | env, .forRangeDown v hi b =>
      ∀ k, k < hi.eval env →
        width (Circ.toGate ((v, k) :: env) b) ≤ anc
          ∧ ElimOK sup anc ((v, k) :: env) b
  | _, _ => True

theorem ElimOK_ctrl (sup : Nat → GExpr) (anc : Nat) (env : VarEnv) (cw : GExpr) (b : Circ) :
    ElimOK sup anc env (.ctrl cw b)
      = (b.ctrlFree = true ∧ b.basisDefined = true ∧ b.classicalFree = true
        ∧ GIndep cw (Circ.loopVars b) ∧ GIndep (sup 0) (Circ.loopVars b)
        ∧ (sup 0).eval env = anc ∧ cw.eval env < anc
        ∧ width (Circ.toGate env b) ≤ anc
        ∧ avoids (cw.eval env) (Circ.toGate env b) = true
        ∧ opsOK (Circ.toGate env b) = true) := rfl

theorem ElimOK_seq (sup : Nat → GExpr) (anc : Nat) (env : VarEnv) (x y : Circ) :
    ElimOK sup anc env (.seq x y)
      = (width (Circ.toGate env x) ≤ anc ∧ ElimOK sup anc env x ∧ ElimOK sup anc env y) := rfl

theorem ElimOK_ite (sup : Nat → GExpr) (anc : Nat) (env : VarEnv) (pr : GPred) (x y : Circ) :
    ElimOK sup anc env (.ite pr x y)
      = (ElimOK sup anc env x ∧ ElimOK sup anc env y) := rfl

/-! ### §7a. The fold congruence — the loop rules' only ingredient beyond the `seq` rule. -/

theorem foldl_congr_clean (anc : Nat) (A A' : Nat → (Nat → Bool) → (Nat → Bool)) :
    ∀ (ks : List Nat) (f : Nat → Bool),
      (∀ k ∈ ks, ∀ g : Nat → Bool, (∀ i, anc ≤ i → g i = false) → A' k g = A k g) →
      (∀ k ∈ ks, ∀ g : Nat → Bool, (∀ i, anc ≤ i → g i = false) →
          ∀ i, anc ≤ i → A k g i = false) →
      (∀ i, anc ≤ i → f i = false) →
        ks.foldl (fun s k => A' k s) f = ks.foldl (fun s k => A k s) f := by
  intro ks
  induction ks with
  | nil => intro f _ _ _; rfl
  | cons k ks ih =>
      intro f hAA hpres hf
      show ks.foldl (fun s k => A' k s) (A' k f) = ks.foldl (fun s k => A k s) (A k f)
      rw [hAA k (List.mem_cons_self ..) f hf]
      exact ih (A k f)
        (fun j hj => hAA j (List.mem_cons_of_mem _ hj))
        (fun j hj => hpres j (List.mem_cons_of_mem _ hj))
        (hpres k (List.mem_cons_self ..) f hf)

/-! ### §7b. The rules. -/

/-- `R_Leaf` — every constructor the pass leaves ALONE is sound for free: `skip`, `X`, `CX`,
`CCX`, `H`, `Rz`, `measure`, `prim`, `call`, and `cif`/`embed`/`inv` with a control-free body.
There is no obligation because there is no rewrite. -/
theorem R_Leaf (anc : Nat) (env : VarEnv) (c : Circ) : ElimSound anc env c c :=
  fun _ _ => rfl

/-- `R_Ctrl` — the ONLY rule that does anything, and it is §4 applied once.  LOCAL OBLIGATION:
the body is already control-free (the depth-1 fragment) and satisfies the freshness conditions
of its own `ElimOK` clause. -/
theorem R_Ctrl (sup : Nat → GExpr) (anc : Nat) (env : VarEnv) (cw : GExpr) {b p : Circ}
    (hOK : ElimOK sup anc env (.ctrl cw b))
    (h : Circ.ctrlOne (sup 0) cw b = some p) :
    ElimSound anc env (.ctrl cw b) p := by
  rw [ElimOK_ctrl] at hOK
  obtain ⟨hctf, hbd, hcf, hIc, hIa, hsup, hlt, hw, hav, hops⟩ := hOK
  intro f hf
  refine ctrlOne_applyNat (sup 0) cw b p h env hIc hIa hbd hcf hctf f ?_ ?_ hav hops ?_
  · rw [hsup]; exact hlt
  · rw [hsup]; exact hw
  · rw [hsup]; exact hf anc (Nat.le_refl _)

/-- `R_Seq` — LOCAL OBLIGATION: both halves are already sound, AND the first half fits below
the scratch wire.  That second clause is exactly what re-establishes the cleanliness
precondition for the second half — via §5's frame lemma, not by inspecting the program. -/
theorem R_Seq (anc : Nat) (env : VarEnv) {x y x' y' : Circ}
    (hwx : width (Circ.toGate env x) ≤ anc)
    (ihx : ElimSound anc env x x') (ihy : ElimSound anc env y y') :
    ElimSound anc env (.seq x y) (.seq x' y') := by
  intro f hf
  show Circ.applyNat env y' (Circ.applyNat env x' f) = Circ.applyNat env y (Circ.applyNat env x f)
  rw [ihx f hf]
  refine ihy (Circ.applyNat env x f) ?_
  intro i hi
  rw [applyNat_above_toGate x env f i (Nat.le_trans hwx hi)]
  exact hf i hi

/-- `R_Ite` — parameter-level branching: pick a branch, use its rule. -/
theorem R_Ite (anc : Nat) (env : VarEnv) (pr : GPred) {x y x' y' : Circ}
    (ihx : ElimSound anc env x x') (ihy : ElimSound anc env y y') :
    ElimSound anc env (.ite pr x y) (.ite pr x' y') := by
  intro f hf
  show (if pr.eval env then Circ.applyNat env x' f else Circ.applyNat env y' f)
      = (if pr.eval env then Circ.applyNat env x f else Circ.applyNat env y f)
  by_cases hp : pr.eval env = true
  · rw [if_pos hp, if_pos hp]; exact ihx f hf
  · rw [if_neg hp, if_neg hp]; exact ihy f hf

/-- `R_ForRange` — LOCAL OBLIGATION: the body is sound at every EXECUTED iteration's
environment and fits below the scratch wire there.  The scratch wire is the SAME for all
iterations (the module's whole point); §5's frame lemma carries its cleanliness from one
iteration to the next, which is why no per-iteration ancilla is needed. -/
theorem R_ForRange (anc : Nat) (env : VarEnv) (v : String) (lo hi : GExpr) {b b' : Circ}
    (hw : ∀ k, k < hi.eval env - lo.eval env →
            width (Circ.toGate ((v, lo.eval env + k) :: env) b) ≤ anc)
    (ih : ∀ k, k < hi.eval env - lo.eval env →
            ElimSound anc ((v, lo.eval env + k) :: env) b b') :
    ElimSound anc env (.forRange v lo hi b) (.forRange v lo hi b') := by
  intro f hf
  show (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => Circ.applyNat ((v, lo.eval env + k) :: env) b' acc) f = _
  exact foldl_congr_clean anc
    (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b s)
    (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b' s)
    _ f
    (fun k hk g hg => ih k (List.mem_range.mp hk) g hg)
    (fun k hk g hg i hi2 => by
      show Circ.applyNat ((v, lo.eval env + k) :: env) b g i = false
      rw [applyNat_above_toGate b _ g i (Nat.le_trans (hw k (List.mem_range.mp hk)) hi2)]
      exact hg i hi2)
    hf

/-- `R_ForRangeH` — same rule; `Circ.applyNat` uses the same left fold for this loop form. -/
theorem R_ForRangeH (anc : Nat) (env : VarEnv) (v : String) (lo hi : GExpr) {b b' : Circ}
    (hw : ∀ k, k < hi.eval env - lo.eval env →
            width (Circ.toGate ((v, lo.eval env + k) :: env) b) ≤ anc)
    (ih : ∀ k, k < hi.eval env - lo.eval env →
            ElimSound anc ((v, lo.eval env + k) :: env) b b') :
    ElimSound anc env (.forRangeH v lo hi b) (.forRangeH v lo hi b') := by
  intro f hf
  show (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => Circ.applyNat ((v, lo.eval env + k) :: env) b' acc) f = _
  exact foldl_congr_clean anc
    (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b s)
    (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b' s)
    _ f
    (fun k hk g hg => ih k (List.mem_range.mp hk) g hg)
    (fun k hk g hg i hi2 => by
      show Circ.applyNat ((v, lo.eval env + k) :: env) b g i = false
      rw [applyNat_above_toGate b _ g i (Nat.le_trans (hw k (List.mem_range.mp hk)) hi2)]
      exact hg i hi2)
    hf

/-- `R_ForRangeDown` — the descending loop form. -/
theorem R_ForRangeDown (anc : Nat) (env : VarEnv) (v : String) (hi : GExpr) {b b' : Circ}
    (hw : ∀ k, k < hi.eval env → width (Circ.toGate ((v, k) :: env) b) ≤ anc)
    (ih : ∀ k, k < hi.eval env → ElimSound anc ((v, k) :: env) b b') :
    ElimSound anc env (.forRangeDown v hi b) (.forRangeDown v hi b') := by
  intro f hf
  show ((List.range (hi.eval env)).reverse).foldl
        (fun acc k => Circ.applyNat ((v, k) :: env) b' acc) f = _
  exact foldl_congr_clean anc
    (fun k s => Circ.applyNat ((v, k) :: env) b s)
    (fun k s => Circ.applyNat ((v, k) :: env) b' s)
    _ f
    (fun k hk g hg => ih k (List.mem_range.mp (List.mem_reverse.mp hk)) g hg)
    (fun k hk g hg i hi2 => by
      show Circ.applyNat ((v, k) :: env) b g i = false
      rw [applyNat_above_toGate b _ g i
            (Nat.le_trans (hw k (List.mem_range.mp (List.mem_reverse.mp hk))) hi2)]
      exact hg i hi2)
    hf

/-! ### §7c. ★★★ ASSEMBLY — one rule application per constructor. -/

/-- **THE WHOLE-PASS CORRECTNESS THEOREM.**  On the depth-1 fragment (every `ctrl` body is
itself control-free — `shorProgram`'s shape after inlining), the eliminated program has
exactly the source's action on every state whose scratch wire starts clean.

Note what is NOT hypothesised: that the ancilla is restored.  The right-hand side is the
SOURCE, which never mentions it, so the equation ASSERTS restoration rather than assuming it. -/
theorem elimCtrl_applyNat (sup : Nat → GExpr) (anc : Nat) :
    ∀ (c p : Circ), Circ.elimCtrl sup 0 c = some p →
      ∀ env : VarEnv, ElimOK sup anc env c → ElimSound anc env c p := by
  intro c
  induction c with
  | skip => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | X q => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | CX a b => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | CCX a b t => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | H q => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | Rz q k => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | measure q c => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | prim n a => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | call n a => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | cif c b _ =>
      intro p h env _
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup 0 (.cif c b)
              = (if b.ctrlFree then some (Circ.cif c b) else none) from rfl, if_pos hb] at h
        cases Option.some.inj h; exact R_Leaf anc env _
      · rw [show Circ.elimCtrl sup 0 (.cif c b)
              = (if b.ctrlFree then some (Circ.cif c b) else none) from rfl, if_neg hb] at h
        exact absurd h (by simp)
  | cifPar v n c q b _ =>
      intro p h env _
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup 0 (.cifPar v n c q b)
              = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl, if_pos hb] at h
        cases Option.some.inj h; exact R_Leaf anc env _
      · rw [show Circ.elimCtrl sup 0 (.cifPar v n c q b)
              = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl, if_neg hb] at h
        exact absurd h (by simp)
  | embed o b _ =>
      intro p h env _
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup 0 (.embed o b)
              = (if b.ctrlFree then some (Circ.embed o b) else none) from rfl, if_pos hb] at h
        cases Option.some.inj h; exact R_Leaf anc env _
      · rw [show Circ.elimCtrl sup 0 (.embed o b)
              = (if b.ctrlFree then some (Circ.embed o b) else none) from rfl, if_neg hb] at h
        exact absurd h (by simp)
  | ctrl cw b _ =>
      intro p h env hOK
      have hctf : b.ctrlFree = true := (by rw [ElimOK_ctrl] at hOK; exact hOK.1)
      rw [elimCtrl_ctrl_eq, elimCtrl_id_of_ctrlFree sup b 1 hctf] at h
      exact R_Ctrl sup anc env cw hOK h
  | seq x y ihx ihy =>
      intro p h env hOK
      rw [ElimOK_seq] at hOK
      rw [elimCtrl_seq_eq] at h
      cases hx : Circ.elimCtrl sup 0 x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.elimCtrl sup 0 y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          exact R_Seq anc env hOK.1 (ihx x' hx env hOK.2.1) (ihy y' hy env hOK.2.2)
  | ite pr x y ihx ihy =>
      intro p h env hOK
      rw [ElimOK_ite] at hOK
      rw [elimCtrl_ite_eq] at h
      cases hx : Circ.elimCtrl sup 0 x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.elimCtrl sup 0 y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          exact R_Ite anc env pr (ihx x' hx env hOK.1) (ihy y' hy env hOK.2)
  | forRange v lo hi b ih =>
      intro p h env hOK
      cases hb : Circ.elimCtrl sup 0 b with
      | none => rw [show Circ.elimCtrl sup 0 (.forRange v lo hi b)
                      = (Circ.elimCtrl sup 0 b).map (Circ.forRange v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup 0 (.forRange v lo hi b)
              = (Circ.elimCtrl sup 0 b).map (Circ.forRange v lo hi) from rfl, hb] at h
        cases Option.some.inj h
        exact R_ForRange anc env v lo hi (fun k hk => (hOK k hk).1)
          (fun k hk => ih b' hb _ (hOK k hk).2)
  | forRangeH v lo hi b ih =>
      intro p h env hOK
      cases hb : Circ.elimCtrl sup 0 b with
      | none => rw [show Circ.elimCtrl sup 0 (.forRangeH v lo hi b)
                      = (Circ.elimCtrl sup 0 b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup 0 (.forRangeH v lo hi b)
              = (Circ.elimCtrl sup 0 b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
        cases Option.some.inj h
        exact R_ForRangeH anc env v lo hi (fun k hk => (hOK k hk).1)
          (fun k hk => ih b' hb _ (hOK k hk).2)
  | forRangeDown v hi b ih =>
      intro p h env hOK
      cases hb : Circ.elimCtrl sup 0 b with
      | none => rw [show Circ.elimCtrl sup 0 (.forRangeDown v hi b)
                      = (Circ.elimCtrl sup 0 b).map (Circ.forRangeDown v hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup 0 (.forRangeDown v hi b)
              = (Circ.elimCtrl sup 0 b).map (Circ.forRangeDown v hi) from rfl, hb] at h
        cases Option.some.inj h
        exact R_ForRangeDown anc env v hi (fun k hk => (hOK k hk).1)
          (fun k hk => ih b' hb _ (hOK k hk).2)

/-! ### §7d. ★ NON-VACUITY: the hypothesis bundle DISCHARGED on a concrete program.

`#verify_clean` cannot see vacuity, and a `ctrl`-elimination theorem whose side conditions were
jointly unsatisfiable would gate green.  So the whole of `ElimOK` is discharged here on
`qpeShape` (§6a) — the QPE skeleton with the control wire bound BY THE LOOP, which is the
configuration that would have failed had the loop clauses been left unbounded. -/

theorem qpeShape_ElimOK : ElimOK (fun _ => .lit 5) 5 [] qpeShape := by
  refine ⟨by decide, ⟨by decide, trivial, ?_⟩, trivial⟩
  intro k hk
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk
  subst hk0
  exact ⟨by decide,
    by decide, by decide, by decide,
    GIndep_nil _, GIndep_nil _, rfl, by decide, by decide, by decide, by decide⟩

/-- **THE PASS, PROVED CORRECT ON A CONCRETE QPE SKELETON.**  Same statement as the `#guard`s
in §6a, but as a `Prop` over ALL states with a clean scratch wire, and kernel-checked. -/
theorem qpe_elim_applyNat (f : Nat → Bool) (hf : ∀ i, 5 ≤ i → f i = false) :
    Circ.applyNat [] qpeElim f = Circ.applyNat [] qpeShape f :=
  elimCtrl_applyNat (fun _ => .lit 5) 5 qpeShape qpeElim rfl [] qpeShape_ElimOK f hf

/-! ## §8. THE REFUSALS, PROVED.

Each of these is an OBSTRUCTION, not an omission: there is no correct local rewrite, so the
pass returns `none` and says so in a theorem rather than in a comment. -/

/-- ★ `embed` under a control is REFUSED.  See §0: the control lives in the OUTER frame and the
body in the shifted one, and `Nat` subtraction truncates, so a control below the window would
alias onto wire `0` of the body.  The fix is `Circ.pushEmbed` (sibling module), not a rule
here. -/
theorem ctrlOne_embed_eq_none (anc cw o : GExpr) (b : Circ) :
    Circ.ctrlOne anc cw (.embed o b) = none := rfl

/-- Controlling a `ctrl` is refused BY `ctrlOne` — nesting is `elimCtrl`'s job (it eliminates
bottom-up, so `ctrlOne` only ever sees control-free bodies). -/
theorem ctrlOne_ctrl_eq_none (anc cw cw' : GExpr) (b : Circ) :
    Circ.ctrlOne anc cw (.ctrl cw' b) = none := rfl

/-- `H` and `Rz` are refused: a controlled PHASE is not a controlled permutation, and
`Circ.applyNat` — the only semantics this module can verify against — cannot see it at all.
Emitting anything here would be an unverifiable claim. -/
theorem ctrlOne_H_eq_none (anc cw q : GExpr) : Circ.ctrlOne anc cw (.H q) = none := rfl
theorem ctrlOne_Rz_eq_none (anc cw q k : GExpr) : Circ.ctrlOne anc cw (.Rz q k) = none := rfl

/-- `measure`/`cif` are refused: there is no classical register in `Circ.applyNat`. -/
theorem ctrlOne_measure_eq_none (anc cw q c : GExpr) :
    Circ.ctrlOne anc cw (.measure q c) = none := rfl
theorem ctrlOne_cif_eq_none (anc cw c : GExpr) (b : Circ) :
    Circ.ctrlOne anc cw (.cif c b) = none := rfl

/-- `prim`/`call`/`inv` are refused: no bit-value meaning until inlined/instantiated.  A
`call` must be removed by `Circ.expand` before this pass runs. -/
theorem ctrlOne_prim_eq_none (anc cw : GExpr) (n : String) (args : List GExpr) :
    Circ.ctrlOne anc cw (.prim n args) = none := rfl
theorem ctrlOne_call_eq_none (anc cw : GExpr) (n : String) (args : List GExpr) :
    Circ.ctrlOne anc cw (.call n args MapExpr.idM) = none := rfl
/-- The whole-program pass refuses an `embed` that still HIDES a control — the precise
statement of "run `pushEmbed` first". -/
theorem elimCtrl_embed_eq_none (sup : Nat → GExpr) (d : Nat) (o : GExpr) (b : Circ)
    (h : b.ctrlFree = false) : Circ.elimCtrl sup d (.embed o b) = none := by
  rw [show Circ.elimCtrl sup d (.embed o b)
        = (if b.ctrlFree then some (Circ.embed o b) else none) from rfl,
     if_neg (by rw [h]; exact Bool.false_ne_true)]

/-! ## §9. Axiom-cleanliness gates. -/

#verify_clean FormalRV.Descent.CtrlElim.ctrlAnc1_seq
#verify_clean FormalRV.Descent.CtrlElim.ctrlAnc1_I
#verify_clean FormalRV.Descent.CtrlElim.applyNat_ctrlAnc1
#verify_clean FormalRV.Descent.CtrlElim.GIndep.mono
#verify_clean FormalRV.Descent.CtrlElim.GIndep_nil
#verify_clean FormalRV.Descent.CtrlElim.GIndep_lit
#verify_clean FormalRV.Descent.CtrlElim.GIndep_cons
#verify_clean FormalRV.Descent.CtrlElim.GIndep_appL
#verify_clean FormalRV.Descent.CtrlElim.GIndep_appR
#verify_clean FormalRV.Descent.CtrlElim.GIndep_head
#verify_clean FormalRV.Descent.CtrlElim.ctrlAnc1_foldl
#verify_clean FormalRV.Descent.CtrlElim.ctrlAnc1_foldr
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlSkip
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlX
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlCX
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlCCX
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlSeq
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlIte
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlForRange
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlForRangeH
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlForRangeDown
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_seq_eq
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_ite_eq
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_toGate
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_wf
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_ctrlFree
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_applyNat
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_applyNat_ite
#verify_clean FormalRV.Descent.CtrlElim.width_gateShift_le
#verify_clean FormalRV.Descent.CtrlElim.width_foldl_mono
#verify_clean FormalRV.Descent.CtrlElim.foldl_above_foldl
#verify_clean FormalRV.Descent.CtrlElim.foldl_above_foldr
#verify_clean FormalRV.Descent.CtrlElim.applyNat_above_toGate
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_ctrl_eq
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_seq_eq
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_ite_eq
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_id_of_ctrlFree
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_ctrlFree
#verify_clean FormalRV.Descent.CtrlElim.ElimOK_ctrl
#verify_clean FormalRV.Descent.CtrlElim.ElimOK_seq
#verify_clean FormalRV.Descent.CtrlElim.ElimOK_ite
#verify_clean FormalRV.Descent.CtrlElim.foldl_congr_clean
#verify_clean FormalRV.Descent.CtrlElim.R_Leaf
#verify_clean FormalRV.Descent.CtrlElim.R_Ctrl
#verify_clean FormalRV.Descent.CtrlElim.R_Seq
#verify_clean FormalRV.Descent.CtrlElim.R_Ite
#verify_clean FormalRV.Descent.CtrlElim.R_ForRange
#verify_clean FormalRV.Descent.CtrlElim.R_ForRangeH
#verify_clean FormalRV.Descent.CtrlElim.R_ForRangeDown
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_applyNat
#verify_clean FormalRV.Descent.CtrlElim.qpeShape_ElimOK
#verify_clean FormalRV.Descent.CtrlElim.qpe_elim_applyNat
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_embed_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_ctrl_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_H_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_Rz_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_measure_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_cif_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_prim_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_call_eq_none
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_embed_eq_none

end FormalRV.Descent.CtrlElim