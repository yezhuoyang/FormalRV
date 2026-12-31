import FormalRV.QParamSpec.Hoare.KetCommands

/-!
# The ket after every command

The tactic `kets` proves `{{ Ensemble Ψ }} C {{ Ensemble Φ }}` for a circuit `C` on a known number
of wires. It writes down the kets after every gate and every measurement, as one does on paper, and
proves each step from the rules `Triple.unitary` and `Triple.outcomes`. `kets_after% P C` is the
assertion `Ensemble Φ` with which the program `C` ends when it starts with `P`.

A coefficient is kept as `∑ a · (n₀ + n₁ ω + n₂ i + n₃ ω i)` over the symbols `a` of the starting
kets, with integers `n` and `ω = e^(iπ/4)`. This is closed under the gates X, Z, H, S, T, CNOT and
Toffoli and under their inverses. The tactic only finds the kets; the kernel checks every equation.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.Kets

open Lean Meta Elab Tactic Qq
open FormalRV.Core

/-- A coefficient: symbols, each with its integers in the basis `1, ω, i, ωi`. -/
abbrev Coef := List (Expr × Int × Int × Int × Int)

/-- A superposition: the exponent of `1/√2`, and the coefficients with their bits. -/
structure Sum where
  power : Nat
  terms : List (Coef × List Bool)
  deriving Inhabited

/-- What a gate multiplies a coefficient by: `±1`, `ω`, `±i`, `-ωi`, or the phase `turn k`. -/
inductive Unit
  | one | minus | omega | i | minusI | minusOmegaI
  | turn (k : Expr)

/-! ## Coefficients as terms -/

/-- The integer combination `n₀ + n₁ ω + n₂ i + n₃ ω i` times a symbol, in its shortest form. -/
def pieces (a : Expr) (n : Int × Int × Int × Int) : MetaM (List (Bool × Expr)) := do
  let one := q((1 : ℂ))
  let isOne := a == one
  let along := [(n.1, none), (n.2.1, some q(Hoare.omega)), (n.2.2.1, some q(Complex.I)),
    (n.2.2.2, some q(Hoare.omega * Complex.I))]
  along.filterMapM fun (n, unit) ↦ do
    if n == 0 then return none
    let number ← if n.natAbs == 1 then pure none else
      some <$> mkAppOptM ``OfNat.ofNat #[q(ℂ), mkRawNatLit n.natAbs, none]
    let factors := number.toList ++ unit.toList ++ (if isOne then [] else [a])
    let some (first : Expr) := factors.head? | return some (n < 0, one)
    return some (n < 0, ← factors.tail.foldlM (fun x y ↦ mkAppM ``HMul.hMul #[x, y]) first)

/-- A coefficient as a term. -/
def coefTerm (c : Coef) : MetaM Expr := do
  match ← c.flatMapM fun (a, n) ↦ pieces a n with
  | [] => return q((0 : ℂ))
  | (negative, first) :: rest =>
      let first ← if negative then mkAppM ``Neg.neg #[first] else pure first
      rest.foldlM (fun sum (negative, next) ↦
        mkAppM (if negative then ``HSub.hSub else ``HAdd.hAdd) #[sum, next]) first

def bitsTerm (b : List Bool) : Expr := toExpr b

/-- A list of pairs of a coefficient and its bits. -/
def pairsTerm (T : List (Expr × List Bool)) : MetaM Expr := do
  mkListLit q(ℂ × List Bool) (← T.mapM fun (c, b) ↦ mkAppM ``Prod.mk #[c, bitsTerm b])

/-- `kets dim k T` as a term. -/
def ketsTerm (dim : Expr) (k : Nat) (T : List (Expr × List Bool)) : MetaM Expr := do
  return mkApp3 (mkConst ``kets) dim (mkNatLit k) (← pairsTerm T)

def Sum.toTerm (dim : Expr) (s : Sum) : MetaM Expr := do
  ketsTerm dim s.power (← s.terms.mapM fun (c, b) ↦ return (← coefTerm c, b))

def ensembleTerm (dim : Expr) (states : List Sum) : MetaM Expr := do
  let kind := mkApp (mkConst ``Ket) dim
  mkAppM ``Ensemble #[← mkListLit kind (← states.mapM (Sum.toTerm dim))]

/-! ## Reading the starting kets -/

partial def readList (e : Expr) : MetaM (List Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, x, rest]) => return x :: (← readList rest)
  | _ => throwError "this list has to be written out:{indentExpr e}"

def readBit (e : Expr) : MetaM Bool := do
  match ← whnf e with
  | .const ``Bool.true _ => return true
  | .const ``Bool.false _ => return false
  | e => throwError "this bit has to be 0 or 1:{indentExpr e}"

def readNat (e : Expr) : MetaM Nat := do
  let some n ← evalNat (← instantiateMVars e) | do
    let .lit (.natVal n) ← whnf e | throwError "this number has to be known:{indentExpr e}"
    return n
  return n

/-- The product in `ℤ[ω]`, where `i = ω²` and `ω⁴ = -1`. -/
def timesNumber : Int × Int × Int × Int → Int × Int × Int × Int → Int × Int × Int × Int
  | (a, b, c, d), (x, y, z, w) => (a * x - b * w - c * z - d * y, a * y + b * x - c * w - d * z,
      a * z + b * y + c * x - d * w, a * w + b * z + c * y + d * x)

/-- A number of `ℤ[ω]`, if the term is one. -/
partial def readNumber? (e : Expr) : MetaM (Option (Int × Int × Int × Int)) := do
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => return (← getNatValue? n <|> pure n.rawNatLit?).map ((·, 0, 0, 0))
  | (``Hoare.omega, _) => return some (0, 1, 0, 0)
  | (``Complex.I, _) => return some (0, 0, 1, 0)
  | (``Neg.neg, #[_, _, a]) => return (← readNumber? a).map (timesNumber (-1, 0, 0, 0))
  | (``HMul.hMul, #[_, _, _, _, a, b]) => do
      let some m ← readNumber? a | return none
      return (← readNumber? b).map (timesNumber m)
  | _ => return none

def add (c d : Coef) : Coef :=
  d.foldl (init := c) fun c (a, n) ↦
    if c.any (·.1 == a) then
      c.map fun (a', m) ↦
        if a' == a then
          (a', m.1 + n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1, m.2.2.2 + n.2.2.2)
        else (a', m)
    else c ++ [(a, n)]

def scale (n : Int × Int × Int × Int) (c : Coef) : Coef := c.map fun (a, m) ↦ (a, timesNumber n m)

/-- A coefficient, as a sum of symbols with numbers of `ℤ[ω]`; what is not one is a symbol. -/
partial def readCoef (e : Expr) : MetaM Coef := do
  if let some n ← readNumber? e then return [(q((1 : ℂ)), n)]
  match e.getAppFnArgs with
  | (``Neg.neg, #[_, _, a]) => return scale (-1, 0, 0, 0) (← readCoef a)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return add (← readCoef a) (← readCoef b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return add (← readCoef a) (scale (-1, 0, 0, 0) (← readCoef b))
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if let some n ← readNumber? a then return scale n (← readCoef b)
      return [(e, 1, 0, 0, 0)]
  | _ => return [(e, 1, 0, 0, 0)]

def readSum (e : Expr) : MetaM Sum := do
  let (``kets, #[_, k, T]) := (← whnfR e).getAppFnArgs
    | throwError "write this ket as `kets dim k [(coefficient, bits), …]`:{indentExpr e}"
  let terms ← (← readList T).mapM fun pair ↦ do
    let (``Prod.mk, #[_, _, c, b]) := (← whnf pair).getAppFnArgs
      | throwError "not a pair of a coefficient and bits:{indentExpr pair}"
    return (← readCoef c, ← (← readList b).mapM readBit)
  return { power := ← readNat k, terms }

def readEnsemble (P : Expr) : MetaM (List Sum) := do
  let (``Ensemble, args) := (← whnfR P).getAppFnArgs
    | throwError "the precondition has to be `Ensemble [ket, …]`:{indentExpr P}"
  (← readList args[1]!).mapM readSum

/-! ## Calculating -/

def Unit.times : Unit → Int × Int × Int × Int → Int × Int × Int × Int
  | .one, n => n
  | .minus, (a, b, c, d) => (-a, -b, -c, -d)
  | .i, (a, b, c, d) => (-c, -d, a, b)
  | .minusI, (a, b, c, d) => (c, d, -a, -b)
  | .omega, (a, b, c, d) => (-d, a, b, c)
  | .minusOmegaI, (a, b, c, d) => (b, c, d, -a)
  | .turn _, n => n

/-- A unit times a coefficient; a phase `turn k` becomes part of the symbols. -/
def Unit.on (unit : Unit) (c : Coef) : MetaM Coef := c.mapM fun (a, n) ↦ do
  let .turn k := unit | return (a, unit.times n)
  let phase := mkApp (mkConst ``Hoare.turn) k
  if a == q((1 : ℂ)) then return (phase, n)
  return (← mkAppM ``HMul.hMul #[phase, a], n)

def Unit.toTerm : Unit → Expr
  | .one => q((1 : ℂ))
  | .minus => q((-1 : ℂ))
  | .omega => q(Hoare.omega)
  | .i => q(Complex.I)
  | .minusI => q(-Complex.I)
  | .minusOmegaI => q(-(Hoare.omega * Complex.I))
  | .turn k => mkApp (mkConst ``Hoare.turn) k

def numbers (c : Coef) : List Int := c.flatMap fun (_, a, b, c, d) ↦ [a, b, c, d]

/-- Collect equal kets, drop those that cancel, and take factors 2 out of the coefficients. -/
partial def Sum.tidy (s : Sum) : Sum :=
  let terms := s.terms.foldl (init := []) fun (T : List (Coef × List Bool)) (c, b) ↦
    if T.any (·.2 == b) then T.map fun (c', b') ↦ if b' == b then (add c' c, b') else (c', b')
    else T ++ [(c, b)]
  let terms := terms.filterMap fun (c, b) ↦
    let c := c.filter fun (_, n) ↦ n != (0, 0, 0, 0)
    if c.isEmpty then none else some (c, b)
  halve { s with terms }
where
  halve (s : Sum) : Sum :=
    if s.power ≥ 2 && !s.terms.isEmpty && s.terms.all fun (c, _) ↦ (numbers c).all (· % 2 == 0) then
      halve { power := s.power - 2, terms := s.terms.map fun (c, b) ↦
        (c.map fun (a, x, y, z, w) ↦ (a, x / 2, y / 2, z / 2, w / 2), b) }
    else s

/-- What a gate does to a basis ket: the power of `1/√2`, and the kets with their units. -/
abbrev Action := Nat × (List Bool → List (Unit × List Bool))

/-- The matrix of a gate or a projector: its action, and the theorem that states it. -/
def action (dim : Expr) (matrix : Expr) : TacticM (Action × Expr) := do
  let below (q : Expr) : TacticM Expr := do mkDecideProof (← mkAppM ``LT.lt #[q, dim])
  let apart (a b : Expr) : TacticM Expr := do mkDecideProof (← mkAppM ``Ne #[a, b])
  let phase (q : Expr) (unit : Unit) (law : Name) : TacticM (Action × Expr) := do
    let i ← readNat q
    return ((0, fun b ↦ [(if b.getD i false then unit else .one, b)]), ← mkAppM law #[← below q])
  match matrix.getAppFnArgs with
  | (``BaseUCom.proj, #[q, _, v]) =>
      let i ← readNat q
      let v' ← readBit v
      return ((0, fun b ↦ if b.getD i false == v' then [(.one, b)] else []),
        ← mkAppM ``acts_proj #[← below q, v])
  | (``Hoare.outcome, #[q, r, _, v]) =>
      let (i, j) := (← readNat q, ← readNat r)
      if ← readBit v then
        return ((0, fun b ↦ if b.getD i false then [(.one, b.set j !b.getD j false)] else []),
          ← mkAppM ``acts_outcome_one #[← below q, ← below r])
      return ((0, fun b ↦ if b.getD i false then [] else [(.one, b)]),
        ← mkAppOptM ``acts_outcome_zero #[none, none, r, ← below q])
  | (``uc_eval, args) =>
      let gate := args.back!
      match gate.getAppFnArgs with
      | (``BaseUCom.X, #[_, q]) =>
          let i ← readNat q
          return ((0, fun b ↦ [(.one, b.set i !b.getD i false)]), ← mkAppM ``acts_X #[← below q])
      | (``BaseUCom.H, #[_, q]) =>
          let i ← readNat q
          return ((1, fun b ↦ [(.one, b.set i false),
              (if b.getD i false then .minus else .one, b.set i true)]),
            ← mkAppM ``acts_H #[← below q])
      | (``Hoare.phase, #[_, q, k]) =>
          let i ← readNat q
          let (unit, law) ← turned k (← mkAppOptM ``acts_phase #[none, none, ← below q, k])
          return ((0, fun b ↦ [(if b.getD i false then unit else .one, b)]), law)
      | (``Hoare.cphase, #[_, a, b, k]) =>
          let (i, j) := (← readNat a, ← readNat b)
          let (unit, law) ← turned k
            (← mkAppOptM ``acts_cphase #[none, none, none, ← below a, ← below b, ← apart a b, k])
          return ((0, fun w ↦ [(if w.getD i false && w.getD j false then unit else .one, w)]), law)
      | (``BaseUCom.Z, #[_, q]) => phase q .minus ``acts_Z
      | (``BaseUCom.S, #[_, q]) => phase q .i ``acts_S
      | (``BaseUCom.SDAG, #[_, q]) => phase q .minusI ``acts_SDAG
      | (``BaseUCom.T, #[_, q]) => phase q .omega ``acts_T
      | (``BaseUCom.TDAG, #[_, q]) => phase q .minusOmegaI ``acts_TDAG
      | (``BaseUCom.CNOT, #[_, c, t]) =>
          let (i, j) := (← readNat c, ← readNat t)
          return ((0, fun b ↦ [(.one, b.set j (b.getD j false ^^ b.getD i false))]),
            ← mkAppM ``acts_CNOT #[← below c, ← below t, ← apart c t])
      | (``BaseUCom.CCX, #[_, a, b, t]) =>
          let (i, j, k) := (← readNat a, ← readNat b, ← readNat t)
          return ((0, fun w ↦ [(.one,
              w.set k (w.getD k false ^^ (w.getD i false && w.getD j false)))]),
            ← mkAppM ``acts_CCX
              #[← below a, ← below b, ← below t, ← apart a b, ← apart a t, ← apart b t])
      | _ => throwError "no rule for the action of this gate on kets:{indentExpr gate}"
  | _ => throwError "no rule for this matrix:{indentExpr matrix}"
where
  /-- The unit `turn k`, written with `i` and `ω` for `k ≤ 2`, also in the law of the gate. -/
  turned (k law : Expr) : MetaM (Unit × Expr) := do
    let (unit, equation) ← match ← readNat k with
      | 0 => pure (Unit.minus, mkConst ``turn_zero)
      | 1 => pure (Unit.minusI, mkConst ``turn_one)
      | 2 => pure (Unit.minusOmegaI, mkConst ``turn_two)
      | _ => return (.turn k, law)
    let some (_, from_, _) := (← inferType equation).eq? | unreachable!
    let abstracted ← kabstract (← inferType law) from_
    let motive := .lam `u q(ℂ) abstracted .default
    return (unit, ← mkEqMP (← mkCongrArg motive equation) law)

/-- Whether two terms are written alike; no number is unfolded. -/
def alike (a b : Expr) : MetaM Bool := withReducibleAndInstances <| isDefEq a b

/-- Prove a goal with a tactic. -/
def prove (goal : Expr) (tac : TSyntax `tactic) : TacticM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar goal
  let rest ← Tactic.run g.mvarId! (evalTactic tac)
  unless rest.isEmpty do throwError "could not prove{indentExpr goal}"
  instantiateMVars g

/-- The equation between two superpositions with the same power of `1/√2`. -/
def sameKet (a b : Expr) : TacticM Expr := do
  if ← alike a b then return ← mkEqRefl b
  prove (← mkEq a b) (← `(tactic|
    (refine kets_congr ?_
     simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
     module)))

/-- The equation `raw = tidy` between a coefficient times a unit and its shortest form. -/
def proveCoef (c : Coef) (unit : Unit) (raw tidy : Expr) : TacticM Expr := do
  let part (f : Int × Int × Int × Int → Int × Int × Int × Int) : TacticM Term := do
    Term.exprToSyntax (← coefTerm (c.map fun (a, n) ↦ (a, f n)))
  let sq ← match unit with
    | .i => some <$> `($(← part fun (_, _, c, d) ↦ (c, d, 0, 0)) * Complex.I_sq)
    | .minusI => some <$> `($(← part fun (_, _, c, d) ↦ (-c, -d, 0, 0)) * Complex.I_sq)
    | .omega => some <$> `($(← part fun (_, b, _, d) ↦ (b, 0, d, 0)) * Hoare.omega_sq
        + $(← part fun (_, _, _, d) ↦ (d, 0, 0, 0)) * Complex.I_sq)
    | .minusOmegaI => some <$> `($(← part fun (_, b, _, _) ↦ (0, 0, -b, 0)) * Hoare.omega_sq
        + $(← part fun (_, _, _, d) ↦ (-d, 0, 0, 0)) * Complex.I ^ 2 * Hoare.omega_sq
        + $(← part fun (_, b, c, d) ↦ (-b, -c, -d, 0)) * Complex.I_sq)
    | _ => pure none
  prove (← mkEq raw tidy) <| ← match sq with
    | some sq => `(tactic| linear_combination $sq:term)
    | none => `(tactic| ring)

/-- `matrix * ψ` for a superposition `ψ`: the result, and the proof of the equation. -/
def apply (dim matrix : Expr) (s : Sum) : TacticM (Sum × Expr) := do
  let ((e, act), law) ← action dim matrix
  let rows := s.terms.flatMap fun (c, b) ↦ (act b).map fun (unit, b') ↦ (c, unit, b')
  let moved ← rows.mapM fun (c, unit, b) ↦ return (← unit.on c, b)
  let result := Sum.tidy { power := s.power + e, terms := moved }
  let before ← s.toTerm dim
  let k := s.power + e
  -- the coefficients as the theorem gives them, and in their shortest form
  let raw ← rows.mapM fun (c, unit, b) ↦
    return (← mkAppM ``HMul.hMul #[← coefTerm c, unit.toTerm], b)
  let short ← moved.mapM fun (c, b) ↦ return (← coefTerm c, b)
  let T := (before.getAppArgs)[2]!
  let lengths ← mkEqRefl q(true)
  let step ← mkAppOptM ``Acts.mul_kets #[dim, none, none, none, law, mkNatLit s.power, T, lengths]
  let given ← ketsTerm dim k raw
  let step ← mkExpectedTypeHint step (← mkEq (← mkAppM ``HMul.hMul #[matrix, before]) given)
  let shortened ← do
    let equations ← (rows.zip (raw.zip short)).mapM fun ((c, unit, _), (r, _), (t, _)) ↦
      proveCoef c unit r t
    let lists ← (equations.zip (short.map (·.2))).foldrM (init := ← mkEqRefl (← pairsTerm []))
      fun (h, b) rest ↦ mkAppM ``pairs_congr #[bitsTerm b, h, rest]
    mkCongrArg (mkApp2 (mkConst ``kets) dim (mkNatLit k)) lists
  let after ← result.toTerm dim
  let collected ← collect dim k short after result
  return (result, ← mkEqTrans (← mkEqTrans step shortened) collected)
where
  /-- Collect equal kets and take out factors 2. -/
  collect (dim : Expr) (k : Nat) (short : List (Expr × List Bool)) (after : Expr) (result : Sum) :
      TacticM Expr := do
    let mut k := k
    let mut terms := short
    let mut now ← ketsTerm dim k terms
    let mut proof ← mkEqRefl now
    while k > result.power do
      k := k - 2
      terms ← terms.mapM fun (c, b) ↦ return (← mkAppM ``HDiv.hDiv #[c, q((2 : ℂ))], b)
      let next ← ketsTerm dim k terms
      let law := mkApp3 (mkConst ``kets_halve) dim (mkNatLit k) (now.getAppArgs[2]!)
      proof ← mkEqTrans proof (← mkExpectedTypeHint law (← mkEq now next))
      now := next
    if ← alike now after then return proof
    mkEqTrans proof (← sameKet now after)

/-- Apply a matrix to every ket of an ensemble; kets that vanish are left out. -/
def takes (dim matrix : Expr) (states : List Sum) : TacticM (List Sum × Expr) := do
  let kind := mkApp (mkConst ``Ket) dim
  let start ← mkAppOptM ``Takes.nil #[dim, matrix]
  states.foldrM (init := ([], start)) fun s (after, rest) ↦ do
    let (next, h) ← apply dim matrix s
    if next.terms.isEmpty then
      let zero ← prove (← mkEq (← next.toTerm dim) (← mkAppOptM ``OfNat.ofNat #[kind, q(0), none]))
        (← `(tactic| simp [kets]))
      return (after, ← mkAppM ``Takes.vanishes #[← mkEqTrans h zero, rest])
    return (next :: after, ← mkAppM ``Takes.ket #[h, rest])

/-- Run a command on an ensemble: the kets in which it ends, and the proof of its triple. -/
partial def run (dim : Expr) (states : List Sum) (command : Expr) : TacticM (List Sum × Expr) := do
  let command ← whnfR (← instantiateMVars command)
  match command.getAppFnArgs with
  | (``Com.cskip, _) => return (states, ← mkAppM ``Triple.skip #[← ensembleTerm dim states])
  | (``Com.useq, #[_, _, one, two]) =>
      let (between, h₁) ← run dim states one
      let (after, h₂) ← run dim between two
      return (after, ← mkAppM ``Triple.seq #[h₁, h₂])
  | (``Com.embedU, args) => circuit states args.back!
  | (``Hoare.measureInto, #[_, q, r]) =>
      let (ones, h₁) ← takes dim (mkApp4 (mkConst ``Hoare.outcome) q r dim q(true)) states
      let (zeros, h₀) ← takes dim (mkApp4 (mkConst ``Hoare.outcome) q r dim q(false)) states
      let after := ones ++ zeros
      joined states command after (← mkAppM ``Triple.measureInto #[h₁, h₀])
  | (``Hoare.onRecord, #[_, r, body]) =>
      let projector (v : Expr) := mkApp3 (mkConst ``BaseUCom.proj) r dim v
      let (ones, h₁) ← takes dim (projector q(true)) states
      let (zeros, h₀) ← takes dim (projector q(false)) states
      let (after, h) ← run dim ones body
      joined states command (after ++ zeros) (← mkAppM ``Triple.onRecord #[h₁, h₀, h])
  | (``Com.meas, #[_, _, q, one, zero]) =>
      let projector (v : Expr) := mkApp3 (mkConst ``BaseUCom.proj) q dim v
      let (ones, h₁) ← takes dim (projector q(true)) states
      let (zeros, h₀) ← takes dim (projector q(false)) states
      let (after₁, t₁) ← run dim ones one
      let (after₀, t₀) ← run dim zeros zero
      joined states command (after₁ ++ after₀) (← mkAppM ``Triple.outcomes #[h₁, h₀, t₁, t₀])
  | _ =>
      let next ← whnf command
      if next == command then throwError "no rule for this command on kets:{indentExpr command}"
      run dim states next
where
  /-- The triple with its lists of kets put together. -/
  joined (states : List Sum) (command : Expr) (after : List Sum) (proof : Expr) :
      TacticM (List Sum × Expr) := do
    let goal ← mkAppM ``Triple #[← ensembleTerm dim states, command, ← ensembleTerm dim after]
    return (after, ← mkExpectedTypeHint proof goal)
  /-- A circuit is followed gate by gate. -/
  circuit (states : List Sum) (u : Expr) : TacticM (List Sum × Expr) := do
    let u ← whnfR u
    match u.getAppFnArgs with
    | (``UCom.seq, #[_, _, one, two]) =>
        let (between, h₁) ← circuit states one
        let (after, h₂) ← circuit between two
        return (after, ← mkAppM ``Triple.circuit #[h₁, h₂])
    | _ =>
        let (after, h) ← takes dim (← mkAppM ``uc_eval #[u]) states
        return (after, ← mkAppOptM ``Triple.unitary #[dim, u, none, none, h])

/-! ## The states that a proof writes down -/

/-- The same superposition with one more factor `1/√2`: every coefficient times `√2 = ω - ωi`. -/
def Sum.raised (s : Sum) : Sum :=
  { power := s.power + 1, terms := s.terms.map fun (c, b) ↦ (scale (0, 1, 0, -1) c, b) }

/-- `Sum.raised`, with the proof that the superposition stays the same. -/
def raise (dim : Expr) (s : Sum) : TacticM (Sum × Expr) := do
  let start ← s.toTerm dim
  let root := q(Hoare.omega - Hoare.omega * Complex.I)
  let raw ← s.terms.mapM fun (c, b) ↦ return (← mkAppM ``HMul.hMul #[root, ← coefTerm c], b)
  let step := mkApp3 (mkConst ``kets_root) dim (mkNatLit s.power) (start.getAppArgs[2]!)
  let step ← mkExpectedTypeHint step (← mkEq start (← ketsTerm dim (s.power + 1) raw))
  let equations ← (s.terms.zip (s.raised.terms.zip raw)).mapM fun ((c, _), (d, _), (r, _)) ↦ do
    let part (f : Int × Int × Int × Int → Int × Int × Int × Int) : TacticM Term := do
      Term.exprToSyntax (← coefTerm (c.map fun (a, n) ↦ (a, f n)))
    prove (← mkEq r (← coefTerm d)) (← `(tactic| linear_combination
      ($(← part fun (_, b, _, d) ↦ (b, 0, d - b, 0)) - $(← part fun (_, _, _, d) ↦ (d, 0, 0, 0))
        * Complex.I ^ 2) * Hoare.omega_sq
      + $(← part fun (_, b, c, d) ↦ (d - b, -c, -d, 0)) * Complex.I_sq))
  let lists ← (equations.zip s.terms).foldrM (init := ← mkEqRefl (← pairsTerm []))
    fun (h, _, b) rest ↦ mkAppM ``pairs_congr #[bitsTerm b, h, rest]
  let shorter ← mkCongrArg (mkApp2 (mkConst ``kets) dim (mkNatLit (s.power + 1))) lists
  return (s.raised, ← mkEqTrans step shorter)

/-- The equation between two superpositions that `Sum.same` finds equal. -/
partial def equate (dim : Expr) (s t : Sum) : TacticM Expr := do
  if s.power < t.power then
    let (s', h) ← raise dim s
    mkEqTrans h (← equate dim s' t)
  else if t.power < s.power then
    let (t', h) ← raise dim t
    mkEqTrans (← equate dim s t') (← mkEqSymm h)
  else sameKet (← s.toTerm dim) (← t.toTerm dim)

/-- Whether two superpositions are the same, whatever the order of their terms and the power of
`1/√2` in front. -/
partial def Sum.same (s t : Sum) : Bool :=
  if s.power < t.power then s.raised.same t else if t.power < s.power then s.same t.raised else
  let sameCoef (c d : Coef) := c.length == d.length && c.all d.contains
  s.terms.length == t.terms.length &&
    s.terms.all fun (c, b) ↦ t.terms.any fun (d, b') ↦ b == b' && sameCoef c d

/-- For every ket of `wanted` its place in `found`, if they are the same kets. -/
def places (found wanted : List Sum) : Option (List Nat) := do
  let taken ← wanted.foldlM (init := []) fun taken s ↦ do
    let i ← (List.range found.length).find? fun i ↦ !taken.contains i && s.same found[i]!
    return taken ++ [i]
  guard (taken.length == found.length)
  return taken

/-- The equation between the kets that were found and the ensemble that is claimed. -/
def settle (dim : Expr) (found : List Sum) (claimed : Expr) (place : MessageData) :
    TacticM Expr := do
  let start ← ensembleTerm dim found
  if ← alike start claimed then return ← mkEqRefl claimed
  let wanted ← readEnsemble claimed
  let some order := places found wanted
    | throwError "{place} the state is{indentExpr start}\nand not{indentExpr claimed}"
  let kind := mkApp (mkConst ``Ket) dim
  let kets ← found.mapM fun s ↦ s.toTerm dim
  -- the same kets in another order, which is a fact about any kets
  let names := kets.toArray.map fun _ ↦ (`ψ, fun _ ↦ pure kind)
  let reordered ← withLocalDeclsD names fun ψs ↦ do
    let after := order.map fun i ↦ ψs[i]!
    let goal ← mkEq (← mkAppM ``Ensemble #[← mkListLit kind ψs.toList])
      (← mkAppM ``Ensemble #[← mkListLit kind after])
    if order == List.range order.length then mkLambdaFVars ψs (← mkEqRefl goal.appArg!) else
      mkLambdaFVars ψs <| ← prove goal <| ← `(tactic|
        (funext ρ
         simp only [Ensemble, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
         congr 1
         abel))
  let first := reordered.beta kets.toArray
  -- every ket as it is claimed
  let equations ← (order.zip (wanted.zip (← readList claimed.appArg!))).mapM fun (i, t, ψ) ↦ do
    mkEqTrans (← equate dim found[i]! t) (← sameKet (← t.toTerm dim) ψ)
  let lists ← equations.foldrM (init := ← mkEqRefl (← mkListLit kind [])) fun h rest ↦
    mkAppM ``cons_congr #[h, rest]
  mkEqTrans first (← mkCongrArg (mkApp (mkConst ``Ensemble) dim) lists)

/-- Run the commands of a sequence, with the states that the proof writes down between them. -/
partial def through (dim : Expr) (states : List Sum) (command : Expr)
    (marks : IO.Ref (Nat × List (Option Expr))) : TacticM (List Sum × Expr) := do
  let command ← whnfR (← instantiateMVars command)
  if let (``Com.useq, #[_, _, one, two]) := command.getAppFnArgs then
    let (between, h₁) ← through dim states one marks
    let (after, h₂) ← through dim between two marks
    return (after, ← mkAppM ``Triple.seq #[h₁, h₂])
  let (after, h) ← run dim states command
  match ← marks.modifyGet fun (n, l) ↦ ((n + 1, l.head?), (n + 1, l.tail)) with
  | (n, some (some claimed)) =>
      let wanted ← readEnsemble claimed
      let shown ← ensembleTerm dim wanted
      let same ← settle dim after shown m!"after command {n}"
      let goal ← mkAppM ``Triple #[← ensembleTerm dim states, command]
      return (wanted, ← mkEqMP (← mkCongrArg goal same) h)
  | _ => return (after, h)

/-- `kets_after% P C` is the assertion with which `C` ends when it starts with the ensemble `P`. -/
syntax (name := ketsAfter) "kets_after% " term:max ppSpace term:max : term

@[inherit_doc ketsAfter, term_elab ketsAfter]
def elabKetsAfter : Term.TermElab := fun stx _ ↦ do
  let `(kets_after% $P $C) := stx | throwUnsupportedSyntax
  let P ← Term.elabTermAndSynthesize P none
  let (``Ensemble, #[dim, _]) := (← whnfR P).getAppFnArgs | throwError "not an ensemble"
  let C ← Term.elabTermAndSynthesize C (← mkAppM ``BaseCom #[dim])
  let states ← readEnsemble P
  let g ← mkFreshExprMVar (mkConst ``True)
  let (after, _) ← (run dim states C { elaborator := .anonymous }).run' { goals := [g.mvarId!] }
  ensembleTerm dim after

/-- `kets` proves `{{ Ensemble Ψ }} C {{ Ensemble Φ }}` by writing the kets after every command.

`kets via [P₁, _, P₃, …]` also checks the states that are written down for after the commands
`1, 2, 3, …` of `C`; `_` leaves one to the calculation. -/
syntax (name := ketsTactic) "kets" (" via " "[" term,* "]")? : tactic

@[tactic ketsTactic, inherit_doc ketsTactic]
def evalKets : Tactic := fun stx ↦ withMainContext do
  let marks ← match stx with
    | `(tactic| kets) => pure #[]
    | `(tactic| kets via [$marks,*]) => pure marks.getElems
    | _ => throwUnsupportedSyntax
  let goal ← whnfR (← instantiateMVars (← getMainTarget))
  let (``Triple, #[dim, P, C, Q]) := goal.getAppFnArgs
    | throwError "`kets` proves a triple"
  let marks ← marks.toList.mapM fun mark ↦ do
    if mark.isOfKind ``Lean.Parser.Term.hole then return none
    let type ← mkAppM ``Predicate #[dim]
    return some (← instantiateMVars (← Term.elabTermAndSynthesize mark type))
  let states ← readEnsemble P
  let start ← settle dim states P m!"at the start"
  let (after, proof) ← through dim states C (← IO.mkRef (0, marks))
  let last ← settle dim after Q m!"at the end"
  let predicate ← mkAppM ``Predicate #[dim]
  let atStart ← withLocalDeclD `P predicate fun p ↦ do
    mkLambdaFVars #[p] (mkApp4 (mkConst ``Triple) dim p C (← ensembleTerm dim after))
  let proof ← if start.isAppOf ``Eq.refl then pure proof else
    mkEqMP (← mkCongrArg atStart start) proof
  let proof ← if last.isAppOf ``Eq.refl then pure proof else
    mkEqMP (← mkCongrArg (mkApp3 (mkConst ``Triple) dim P C) last) proof
  closeMainGoal `kets proof

end FormalRV.QParamSpec.Hoare.Kets
