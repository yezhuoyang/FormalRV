import FormalRV.Descent.PPMCompile
import FormalRV.Verifier.ProofGate

/-!
# Parametric PPM programs and the parametric compiler

`Circ.rots?` evaluates every `GExpr` to a `Nat`, so its output is a ground program, one artifact per
parameter tuple. This module defines the parametric route instead: `Circ.toPPMSym` maps a parametric
`Circ` to a parametric `PPMSym`, changing only the gates and leaving every parameter and every loop
exactly where it was. The leaves are symbolic gates (`GateS`); ancillas and outcome slots are never
named but allocated by the elaborator `PPMSym.elab`, exactly as `lowerFlat` threads them. So the
parametric PPM program is the `Circ` skeleton with `X`/`CX`/`CCX` leaves reinterpreted as their PPM
blocks.

## The commuting square

`paramPPM` and `groundPPM` compare the two routes on concrete parameter tuples. The per-rule
obligation `SqAt` says that if the parametric compiler succeeds, its instantiation is the ground
compilation; the rules `P_Skip` through `P_ForRangeH` prove it for each constructor, `sqAt`
assembles them, and `toPPMSym_elab` shows that the parametric compilation instantiates to the ground
one at every environment. Every semantic theorem proved about the ground route therefore transfers
to the parametric route.
-/

namespace FormalRV.Descent
open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)

/-- A symbolic reversible gate: qubit indices are `GExpr`, not `Nat`. -/
inductive GateS where
  | I
  | X   (q : GExpr)
  | CX  (a b : GExpr)
  | CCX (a b c : GExpr)
deriving Repr, DecidableEq

/-- Instantiate a symbolic gate at an offset. -/
def GateS.eval (env : VarEnv) (aenv : ArrEnv) (off : Nat) : GateS → Gate
  | .I         => .I
  | .X q       => .X (off + q.eval env aenv)
  | .CX a b    => .CX (off + a.eval env aenv) (off + b.eval env aenv)
  | .CCX a b c => .CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + c.eval env aenv)

/-- **The parametric PPM program.**  The `Circ` skeleton — loops stay loops, `m` stays `m` —
with gate leaves standing for their PPM teleport blocks. -/
inductive PPMSym where
  | gate         (g : GateS)
  | app          (a b : PPMSym)
  | embed        (off : GExpr) (body : PPMSym)
  | ite          (cond : GPred) (thenB elseB : PPMSym)
  | forRange     (loopVar : String) (lo hi : GExpr) (body : PPMSym)
  | forRangeH    (loopVar : String) (lo hi : GExpr) (body : PPMSym)
  | forRangeDown (loopVar : String) (hi : GExpr) (body : PPMSym)
deriving Repr, DecidableEq

/-- **The parametric compiler.**  `Circ → PPMSym`: structure-preserving, no evaluation. -/
def Circ.toPPMSym : Circ → Option PPMSym
  | .skip        => some (.gate .I)
  | .X q         => some (.gate (.X q))
  | .CX a b      => some (.gate (.CX a b))
  | .CCX a b c   => some (.gate (.CCX a b c))
  | .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .call _ _ _ | .prim _ _ | .ctrl _ _ => none
  | .cifPar _ _ _ _ _ => none
  | .embed o b   => (Circ.toPPMSym b).map (PPMSym.embed o)
  | .ite p x y   => match Circ.toPPMSym x, Circ.toPPMSym y with
                    | some x', some y' => some (.ite p x' y')
                    | _, _ => none
  | .seq a b     => match Circ.toPPMSym a, Circ.toPPMSym b with
                    | some a', some b' => some (.app a' b')
                    | _, _ => none
  | .forRange v lo hi b  => (Circ.toPPMSym b).map (PPMSym.forRange v lo hi)
  | .forRangeH v lo hi b => (Circ.toPPMSym b).map (PPMSym.forRangeH v lo hi)
  | .forRangeDown v hi b => (Circ.toPPMSym b).map (PPMSym.forRangeDown v hi)

/-- The symbolic rotation sequence a parametric program denotes at a given environment. -/
def PPMSym.rots (env : VarEnv) (aenv : ArrEnv) (off : Nat) : PPMSym → List Rot
  | .gate g      => gateRots (g.eval env aenv off)
  | .app p q     => PPMSym.rots env aenv off p ++ PPMSym.rots env aenv off q
  | .embed o b   => PPMSym.rots env aenv (off + o.eval env aenv) b
  | .ite p x y   => if p.eval env aenv then PPMSym.rots env aenv off x
                                        else PPMSym.rots env aenv off y
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ PPMSym.rots ((v, lo.eval env aenv + k) :: env) aenv off b) []
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => PPMSym.rots ((v, lo.eval env aenv + k) :: env) aenv off b ++ acc) []
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ PPMSym.rots ((v, k) :: env) aenv off b) []

/-- **The elaborator**: instantiate the parameters and allocate ancillas/slots. -/
def PPMSym.elab (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (p : PPMSym) : PPMProg :=
  lowerFlat a s (PPMSym.rots env aenv off p)

/-! ## Validation first: does the parametric route agree with the ground route on the real
vanilla-Shor arithmetic, at several different parameter tuples? -/

def paramPPM (bits N a ainv : Nat) : PPMProg :=
  match Circ.toPPMSym (shorArith bits N a ainv) with
  | some p => p.elab [] [] 0 40 0
  | none   => []

def groundPPM (bits N a ainv : Nat) : PPMProg :=
  (Circ.toPPM? [] [] 0 40 0 (shorArith bits N a ainv)).getD []

-- The commuting square, numerically, at four parameter tuples
#guard paramPPM 2 3 2 2 == groundPPM 2 3 2 2
#guard paramPPM 2 3 1 1 == groundPPM 2 3 1 1
#guard paramPPM 3 5 2 3 == groundPPM 3 5 2 3
#guard paramPPM 3 7 3 5 == groundPPM 3 7 3 5

#eval (paramPPM 2 3 2 2).length
#eval (paramPPM 3 5 2 3).length

/-! ## The commuting square, rule by rule.

**Soundness direction.**  `SqAt` says: *if* the parametric compiler produces a program, then
instantiating it gives exactly what the ground compiler produces.  Failure to compile is not a
soundness violation, and the one-directional form is what makes the loop rules true — an empty
loop whose body does not compile has `rots? = some []` but `toPPMSym = none`, so the biconditional
form is false.  (Found by `#guard`, not by wishful thinking.)

Consequence: every semantic theorem already proved about the ground route (`toPPM?_denote`,
`toPPM?_magicT`, …) transfers to the parametric route verbatim, with no new semantics. -/

section Bridges
variable (F : Nat → List Rot)

theorem foldl_some_bridge :
    ∀ (ks : List Nat) (acc : List Rot),
      ks.foldl (fun a k => match a, (some (F k) : Option (List Rot)) with
                           | some g, some t => some (g ++ t) | _, _ => none) (some acc)
        = some (ks.foldl (fun a k => a ++ F k) acc) := by
  intro ks
  induction ks with
  | nil => intro acc; rfl
  | cons k ks ih => intro acc; exact ih _

theorem foldr_some_bridge :
    ∀ (ks : List Nat),
      ks.foldr (fun k a => match (some (F k) : Option (List Rot)), a with
                           | some g, some t => some (g ++ t) | _, _ => none) (some [])
        = some (ks.foldr (fun k a => F k ++ a) []) := by
  intro ks
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.foldr_cons, ih]
end Bridges

/-- The per-rule obligation: **if** the parametric compiler succeeds, its instantiation is the
ground compilation. -/
def SqAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) (c : Circ) : Prop :=
  ∀ p, Circ.toPPMSym c = some p →
    Circ.rots? env aenv off c = some (PPMSym.rots env aenv off p)

/-! ### Leaf rules — local, one constructor each. -/
theorem P_Skip (env aenv off) : SqAt env aenv off .skip := by rintro p ⟨rfl⟩; rfl
theorem P_X (env aenv off) (q) : SqAt env aenv off (.X q) := by rintro p ⟨rfl⟩; rfl
theorem P_CX (env aenv off) (a b) : SqAt env aenv off (.CX a b) := by rintro p ⟨rfl⟩; rfl
theorem P_CCX (env aenv off) (a b c) : SqAt env aenv off (.CCX a b c) := by rintro p ⟨rfl⟩; rfl

/-! ### Out-of-fragment rules — the parametric compiler refuses, so vacuously sound. -/
theorem P_H (env aenv off) (q) : SqAt env aenv off (.H q) := by intro p hp; cases hp
theorem P_Rz (env aenv off) (q k) : SqAt env aenv off (.Rz q k) := by intro p hp; cases hp
theorem P_Measure (env aenv off) (q c) : SqAt env aenv off (.measure q c) := by intro p hp; cases hp
theorem P_Cif (env aenv off) (c b) : SqAt env aenv off (.cif c b) := by intro p hp; cases hp
theorem P_CifPar (env aenv off) (v n c q b) : SqAt env aenv off (.cifPar v n c q b) := by
  intro p hp; cases hp
theorem P_Prim (env aenv off) (n args) : SqAt env aenv off (.prim n args) := by intro p hp; cases hp
theorem P_Call (env aenv off) (n args) : SqAt env aenv off (.call n args MapExpr.idM) := by
  intro p hp; cases hp
theorem P_Ctrl (env aenv off) (c b) : SqAt env aenv off (.ctrl c b) := by intro p hp; cases hp

/-! ### Structural rules — each hypothesis is the sub-obligation. -/

/-- `[P-Seq]` -/
theorem P_Seq {env aenv off} {a b : Circ}
    (ha : SqAt env aenv off a) (hb : SqAt env aenv off b) : SqAt env aenv off (a ⨾ b) := by
  intro p hp
  cases h1 : Circ.toPPMSym a with
  | none => simp [Circ.toPPMSym, h1] at hp
  | some x =>
    cases h2 : Circ.toPPMSym b with
    | none => simp [Circ.toPPMSym, h1, h2] at hp
    | some y =>
      simp only [Circ.toPPMSym, h1, h2, Option.some.injEq] at hp
      subst hp
      show (match Circ.rots? env aenv off a, Circ.rots? env aenv off b with
            | some g, some t => some (g ++ t) | _, _ => none) = _
      rw [ha x h1, hb y h2]; rfl

/-- `[P-Embed]` — the body at the shifted offset. -/
theorem P_Embed {env aenv off} {o : GExpr} {b : Circ}
    (hb : SqAt env aenv (off + o.eval env aenv) b) : SqAt env aenv off (.embed o b) := by
  intro p hp
  cases h : Circ.toPPMSym b with
  | none => simp [Circ.toPPMSym, h] at hp
  | some y =>
      simp only [Circ.toPPMSym, h, Option.map_some, Option.some.injEq] at hp
      subst hp
      exact hb y h

/-- `[P-Ite]` — both branches. -/
theorem P_Ite {env aenv off} {p : GPred} {a b : Circ}
    (ha : SqAt env aenv off a) (hb : SqAt env aenv off b) : SqAt env aenv off (.ite p a b) := by
  intro q hq
  cases h1 : Circ.toPPMSym a with
  | none => simp [Circ.toPPMSym, h1] at hq
  | some x =>
    cases h2 : Circ.toPPMSym b with
    | none => simp [Circ.toPPMSym, h1, h2] at hq
    | some y =>
      simp only [Circ.toPPMSym, h1, h2, Option.some.injEq] at hq
      subst hq
      show (if p.eval env aenv then Circ.rots? env aenv off a
            else Circ.rots? env aenv off b)
           = some (if p.eval env aenv then PPMSym.rots env aenv off x
                                       else PPMSym.rots env aenv off y)
      by_cases hp : p.eval env aenv = true
      · rw [ite_eq_left hp, ite_eq_left hp]; exact ha x h1
      · rw [ite_eq_right hp, ite_eq_right hp]; exact hb y h2

/-- `[P-ForRange]` — the body at every iteration. -/
theorem P_ForRange {env aenv off} {v : String} {lo hi : GExpr} {b : Circ}
    (hb : ∀ k, SqAt ((v, lo.eval env aenv + k) :: env) aenv off b) :
    SqAt env aenv off (.forRange v lo hi b) := by
  intro p hp
  cases h : Circ.toPPMSym b with
  | none => simp [Circ.toPPMSym, h] at hp
  | some b' =>
    simp only [Circ.toPPMSym, h, Option.map_some, Option.some.injEq] at hp
    subst hp
    show (List.range _).foldl _ (some []) = _
    show _ = some ((List.range _).foldl _ [])
    have hk : ∀ k, Circ.rots? ((v, lo.eval env aenv + k) :: env) aenv off b
        = some (PPMSym.rots ((v, lo.eval env aenv + k) :: env) aenv off b') :=
      fun k => hb k b' h
    simp only [hk]
    exact foldl_some_bridge _ _ []

/-- `[P-ForRangeDown]` -/
theorem P_ForRangeDown {env aenv off} {v : String} {hi : GExpr} {b : Circ}
    (hb : ∀ k, SqAt ((v, k) :: env) aenv off b) :
    SqAt env aenv off (.forRangeDown v hi b) := by
  intro p hp
  cases h : Circ.toPPMSym b with
  | none => simp [Circ.toPPMSym, h] at hp
  | some b' =>
    simp only [Circ.toPPMSym, h, Option.map_some, Option.some.injEq] at hp
    subst hp
    show ((List.range _).reverse).foldl _ (some []) = _
    show _ = some (((List.range _).reverse).foldl _ [])
    have hk : ∀ k, Circ.rots? ((v, k) :: env) aenv off b
        = some (PPMSym.rots ((v, k) :: env) aenv off b') := fun k => hb k b' h
    simp only [hk]
    exact foldl_some_bridge _ _ []

/-- `[P-ForRangeH]` -/
theorem P_ForRangeH {env aenv off} {v : String} {lo hi : GExpr} {b : Circ}
    (hb : ∀ k, SqAt ((v, lo.eval env aenv + k) :: env) aenv off b) :
    SqAt env aenv off (.forRangeH v lo hi b) := by
  intro p hp
  cases h : Circ.toPPMSym b with
  | none => simp [Circ.toPPMSym, h] at hp
  | some b' =>
    simp only [Circ.toPPMSym, h, Option.map_some, Option.some.injEq] at hp
    subst hp
    show (List.range _).foldr _ (some []) = _
    show _ = some ((List.range _).foldr _ [])
    have hk : ∀ k, Circ.rots? ((v, lo.eval env aenv + k) :: env) aenv off b
        = some (PPMSym.rots ((v, lo.eval env aenv + k) :: env) aenv off b') :=
      fun k => hb k b' h
    simp only [hk]
    exact foldr_some_bridge _ _

/-- **The square commutes.**  One rule application per constructor. -/
theorem sqAt : ∀ (c : Circ) (env : VarEnv) (aenv : ArrEnv) (off : Nat), SqAt env aenv off c := by
  intro c
  induction c with
  | skip => exact P_Skip
  | X q => exact fun e a o => P_X e a o q
  | CX x y => exact fun e a o => P_CX e a o x y
  | CCX x y z => exact fun e a o => P_CCX e a o x y z
  | H q => exact fun e a o => P_H e a o q
  | Rz q k => exact fun e a o => P_Rz e a o q k
  | measure q c => exact fun e a o => P_Measure e a o q c
  | cif c b _ => exact fun e a o => P_Cif e a o c b
  | cifPar v n c q b _ => exact fun e a o => P_CifPar e a o v n c q b
  | prim n args => exact fun e a o => P_Prim e a o n args
  | call n args => exact fun e a o => P_Call e a o n args
  | ctrl c b _ => exact fun e a o => P_Ctrl e a o c b
  | embed o b ih => exact fun e a off => P_Embed (ih e a _)
  | ite p x y ihx ihy => exact fun e a o => P_Ite (ihx e a o) (ihy e a o)
  | seq x y ihx ihy => exact fun e a o => P_Seq (ihx e a o) (ihy e a o)
  | forRange v lo hi b ih => exact fun e a o => P_ForRange (fun k => ih _ a o)
  | forRangeH v lo hi b ih => exact fun e a o => P_ForRangeH (fun k => ih _ a o)
  | forRangeDown v hi b ih => exact fun e a o => P_ForRangeDown (fun k => ih _ a o)

/-- **The parametric compilation instantiates to the ground one**, at every environment.
Therefore every semantic theorem already proved about the ground route transfers verbatim. -/
theorem toPPMSym_elab (c : Circ) (p : PPMSym) (h : Circ.toPPMSym c = some p)
    (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    Circ.toPPM? env aenv off a s c = some (PPMSym.elab env aenv off a s p) := by
  show (Circ.rots? env aenv off c).map (lowerFlat a s) = _
  rw [sqAt c env aenv off p h]
  rfl

/-! ## Axiom-cleanliness gates. -/

#verify_clean FormalRV.Descent.foldl_some_bridge
#verify_clean FormalRV.Descent.foldr_some_bridge
-- the rules, each separately checkable
#verify_clean FormalRV.Descent.P_Seq
#verify_clean FormalRV.Descent.P_Embed
#verify_clean FormalRV.Descent.P_Ite
#verify_clean FormalRV.Descent.P_ForRange
#verify_clean FormalRV.Descent.P_ForRangeH
#verify_clean FormalRV.Descent.P_ForRangeDown
-- and the assembly + the transfer theorem
#verify_clean FormalRV.Descent.sqAt
#verify_clean FormalRV.Descent.toPPMSym_elab

end FormalRV.Descent
