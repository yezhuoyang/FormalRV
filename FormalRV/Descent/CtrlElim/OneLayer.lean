import FormalRV.Descent.PPMCompile
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Verifier.ProofGate

/-!
# Eliminating one layer of control

`ctrlAnc1` controls a Toffoli through one ancilla that is clean again after its own three gates,
`Circ.ctrlOne` controls a whole circuit by one rule per constructor, and `ctrlOne_toGate` proves
it correct. `CtrlElim` applies the layer to a whole program.
-/

namespace FormalRV.Descent.CtrlElim
-- Re-opened so references to sibling Descent modules still resolve unqualified.
open FormalRV.Descent

open FormalRV.PauliRotation
open FormalRV.QParam.GateLang
open FormalRV.Core (Gate update update_apply)
open FormalRV.Arithmetic
open FormalRV.Resource (width)

/-! ## §1. Gate level: one control layer through one reused ancilla. -/

/-- **Total quantum control with a single reused ancilla.**  Identical to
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

/-! ### Numeric validation before any proof (the repo's own standing rule).

Two Toffolis in sequence, sharing one ancilla (wire 5).  If reuse were unsound the second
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
-- One ancilla for two Toffolis — `ctrlAnc` would have used two.
#guard width cTwoToff = 6
#guard (ctrlAnc 4 5 twoToff).2 = 7

/-- **Single-ancilla control is correct.**  With `anc` above everything `g` touches and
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
      -- The reuse step: the shared ancilla is `0` again before `h` starts.
      have hanc' : (if f c then Gate.applyNat g f else f) anc = false := by
        by_cases hfc : f c
        · simp only [hfc, ite_true]; rw [applyNat_above g f anc hw.1]; exact hanc
        · simpa [hfc] using hanc
      rw [ihh _ hc hw.2 hav.2 hops.2 hanc', hfc']
      by_cases hfc : f c
      · simp [hfc]
      · simp [hfc]

/-! ## §2. `Circ` level: `ctrlOne`, one control layer, as inductive rules on the AST.

`anc` and `cw` are `GExpr`s, not `Nat`s: the pass runs on the un-unrolled program, so the
control wire of `shorProgram`'s QPE loop is the loop variable `var "j"` and only acquires a
value at each iteration.  That in turn forces the one hygiene side condition below. -/

/-- The loop variables a program binds.  A `GExpr` used as a wire index inside the program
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

/-- **Control elimination, one layer.**  `ctrlOne anc cw b` is a `ctrl`-free program acting as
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

/-! ### §2b. Numeric validation, before any proof.

Three objects, every input assignment, checking both halves of the specification: the action
matches `if f cw then <body action> else f`, and the shared ancilla comes back to `0`. -/

/-- A single controlled Toffoli: control = wire 3, shared ancilla = wire 4. -/
def gToff : Circ := .CCX (.lit 0) (.lit 1) (.lit 2)
def cToff1 : Circ := (Circ.ctrlOne (.lit 4) (.lit 3) gToff).getD .skip
/-- A controlled two-Toffoli sequence: control = wire 4, shared ancilla = wire 5.
    This is the object that would break if the ancilla could not be reused. -/
def gSeq : Circ := .seq (.CCX (.lit 0) (.lit 1) (.lit 2)) (.CCX (.lit 1) (.lit 2) (.lit 3))
def cSeq1 : Circ := (Circ.ctrlOne (.lit 5) (.lit 4) gSeq).getD .skip
/-- A controlled loop whose body's wires depend on the loop variable — the case that forced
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

/-! ## §3. Rule-by-rule structure.

`CtrlSound anc cw env b p` is the local obligation: `p`'s gate-level meaning at `env` is `b`'s,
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

/-- `R_CtrlX` — a controlled `X` is a `CX`.  Correct for any wires; the side condition
`q ≠ cw` is not needed for the structure, only for the action (§4, via `avoids`). -/
theorem R_CtrlX (anc cw q : GExpr) (env : VarEnv) :
    Circ.ctrlOne anc cw (.X q) = some (.CX cw q) ∧ CtrlSound anc cw env (.X q) (.CX cw q) :=
  ⟨rfl, rfl⟩

/-- `R_CtrlCX` — a controlled `CX` is a Toffoli.  No ancilla: `Gate` has a two-control gate. -/
theorem R_CtrlCX (anc cw a b : GExpr) (env : VarEnv) :
    Circ.ctrlOne anc cw (.CX a b) = some (.CCX cw a b)
      ∧ CtrlSound anc cw env (.CX a b) (.CCX cw a b) :=
  ⟨rfl, rfl⟩

/-- `R_CtrlCCX` — the only rule that needs the ancilla, and the reason `Gate.ctrlBy` is
`none` here.  `cw ∧ a` is computed into `anc`, used as the control of `b → t`, and uncomputed
in the same block; that immediate uncompute is what licenses reusing `anc` everywhere else. -/
theorem R_CtrlCCX (anc cw a b t : GExpr) (env : VarEnv) :
    Circ.ctrlOne anc cw (.CCX a b t)
        = some (.seq (.seq (.CCX cw a anc) (.CCX anc b t)) (.CCX cw a anc))
      ∧ CtrlSound anc cw env (.CCX a b t)
          (.seq (.seq (.CCX cw a anc) (.CCX anc b t)) (.CCX cw a anc)) :=
  ⟨rfl, rfl⟩

/-- `R_CtrlSeq` — local obligation: assumes both subprograms are already correctly
controlled, and establishes the composite.  This is the rule that consumes §1's ancilla
Reuse: `p'` and `q'` borrow the same wire. -/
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

/-- `R_CtrlIte` — parameter-level branching commutes with control: the predicate is classical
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
    · rw [ite_eq_left h, ihx]
      show _ = ctrlAnc1 _ _ (if pr.eval env then _ else _)
      rw [ite_eq_left h]
    · rw [ite_eq_right h, ihy]
      show _ = ctrlAnc1 _ _ (if pr.eval env then _ else _)
      rw [ite_eq_right h]

/-- `R_CtrlForRange` — the rule the per-Toffoli ancilla counter could not state.  The
control is pushed into the loop body and the same `anc` serves every iteration; with
`ctrlAnc`'s threaded counter the ancilla index would have to depend on the trip count, which
is not a `GExpr`.  Local obligation: the body is already correctly controlled at every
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

/-! ### §3c. Assembly — one rule application per constructor.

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

/-- **The structure theorem.**  Wherever `ctrlOne` succeeds, the program it produces has, at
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
of the bridge's hypotheses hold of the output unconditionally.  (`ctrlFree` is the main one; the
other two come from the same induction and are what §4 needs.) -/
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

/-- **`ctrlOne` produces a control-free program** — the property that unblocks
`Circ.rots?` / `Circ.toPPM?`. -/
theorem ctrlOne_ctrlFree (anc cw : GExpr) (b p : Circ) (h : Circ.ctrlOne anc cw b = some p) :
    p.ctrlFree = true := (ctrlOne_wf anc cw b p h).1

/-! ## §4. The correctness theorem for one control layer.

Assembled from three ingredients:

  * §3c `ctrlOne_toGate`      — the structure (rule by rule).
  * §1  `applyNat_ctrlAnc1`   — the action of the single-ancilla scheme.
  * `CircGateBridge.applyNat_eq_toGate` — `Circ.applyNat = Gate.applyNat ∘ Circ.toGate` on the
    reversible control-free fragment, which is where §3d puts the output and where the
    hypotheses put the source.

The five side conditions: the control is below the ancilla, the body fits below the ancilla, the
body never writes the control wire (`avoids`), the body's gates are non-degenerate (`opsOK`), and
the ancilla starts at `0`. The conclusion implies that the ancilla is restored, because the
right-hand side is the source program, which never mentions it. -/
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
  rw [congrFun (FormalRV.Shor.ProgramAdapters.CircGateBridge.applyNat_eq_toGate b hbd hcf hctf env)
    f]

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

/-! ## §5. A reusable frame lemma: a `Circ` never touches a wire above its `toGate` width.

This is what makes control elimination compose: after one controlled subprogram has run, the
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

/-- **The frame lemma.**  `Circ.toGate` drops controls but keeps every wire, so its `width`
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
      simp only [setBit]; rw [ite_eq_right (by omega)]
  | CX a b =>
      intro env f i hle; simp only [Circ.toGate, width, Nat.max_le] at hle
      show setBit f (b.eval env) _ i = f i
      simp only [setBit]; rw [ite_eq_right (by omega)]
  | CCX a b t =>
      intro env f i hle; simp only [Circ.toGate, width, Nat.max_le] at hle
      show setBit f (t.eval env) _ i = f i
      simp only [setBit]; rw [ite_eq_right (by omega)]
  | ctrl cw b ih =>
      intro env f i hle
      show (if f (cw.eval env) then Circ.applyNat env b f else f) i = f i
      by_cases hc : f (cw.eval env)
      · rw [ite_eq_left hc]; exact ih env f i hle
      · rw [ite_eq_right hc]
  | embed o b ih =>
      intro env f i hle
      show (if o.eval env ≤ i then
              Circ.applyNat env b (fun j => f (j + o.eval env)) (i - o.eval env) else f i) = f i
      by_cases hd : o.eval env ≤ i
      · rw [ite_eq_left hd, ih env _ (i - o.eval env) (width_gateShift_le _ _ i hle)]
        congr 1; omega
      · rw [ite_eq_right hd]
  | ite pr x y ihx ihy =>
      intro env f i hle
      show (if pr.eval env then Circ.applyNat env x f else Circ.applyNat env y f) i = f i
      by_cases hp : pr.eval env = true
      · rw [ite_eq_left hp]
        refine ihx env f i ?_
        have : Circ.toGate env (.ite pr x y) = Circ.toGate env x := by
          show (if pr.eval env then _ else _) = _; rw [ite_eq_left hp]
        rwa [this] at hle
      · rw [ite_eq_right hp]
        refine ihy env f i ?_
        have : Circ.toGate env (.ite pr x y) = Circ.toGate env y := by
          show (if pr.eval env then _ else _) = _; rw [ite_eq_right hp]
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

end FormalRV.Descent.CtrlElim
