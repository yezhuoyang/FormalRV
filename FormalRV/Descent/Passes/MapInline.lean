import FormalRV.QParam.GateLang

/-!
# Map inlining, as a function

The OCaml normaliser `compiler/lib/prog_to_qppm/map_inline.ml` (`Map_inline.apply`) inlines every
call whose placement is not affine (`@ jcTri(…)`, any map other than `#i` or `#i + b`) into its
caller's body, before the `.prog → .qppm` pass chain, which admits identity and shift placements
only.  This module is its Lean mirror, term for term:

* every gadget body, then the program body, is walked once;
* a call is kept when it is outside every inlined body and its map is affine; otherwise the
  callee's body is walked in its place, its formals bound to the actual expressions, its wires
  sent through the composed placement (`#i` of the outer map replaced by the inner map), an
  `embed` folded into the placement;
* every binder keeps its name and shadows the formals it rebinds; a record slot, a rotation index
  and a loop bound are not wires and are not placed.  On a call-free body the walk is the
  elaborator's own `Circ.substE` followed by `Circ.place` (`inl_callFree`).

`mapInline` refuses (`none`) where the OCaml refuses: a table placement, a recursive mapped closure,
an unknown callee or a wrong arity, a binder that would capture an actual expression or the
placement, and when its inlining depth runs out.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.MapInline

open FormalRV.Shor.Program.GateLang

/-- Does the expression mention the variable? -/
def mentions (v : String) : GExpr → Bool
  | .var s => s == v
  | .lit _ => false
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => mentions v a || mentions v b
  | .idx _ i => mentions v i
  | .ifLt x y a b => mentions v x || mentions v y || mentions v a || mentions v b
  | .tableMax _ b => mentions v b
  | .recBand lo hi st => mentions v lo || mentions v hi || mentions v st

/-- An affine placement: `#i`, `#i + b` or `b + #i` with `b` free of `#i`. -/
def affine : MapExpr → Bool
  | .gen (.var v) => v == idxVar
  | .gen (.add a b) =>
      (a == .var idxVar && !mentions idxVar b) || (b == .var idxVar && !mentions idxVar a)
  | _ => false

/-- Does a body contain a call that is not affinely placed? -/
def needed : Circ → Bool
  | .call _ _ m => !affine m
  | .seq a b | .ite _ a b => needed a || needed b
  | .cif _ b | .cifPar _ _ _ _ b | .ctrl _ b | .embed _ b | .forRange _ _ _ b
  | .forRangeH _ _ _ b | .forRangeDown _ _ b => needed b
  | _ => false

/-- A wire through the placement: `π[#i := x]`, or `x` outside every placement. -/
def placeW (π : Option GExpr) (x : GExpr) : GExpr :=
  match π with
  | none => x
  | some m => m.subst [(idxVar, x)]

/-- Entering a binder `v`: the formals it shadows are dropped; `none` when an actual expression or
the placement mentions it. -/
def bindV (v : String) (σ : List (String × GExpr)) (π : Option GExpr) :
    Option (List (String × GExpr)) :=
  let σ' := σ.filter (fun q => q.1 != v)
  if σ'.any (fun q => mentions v q.2) || (match π with | some m => mentions v m | none => false)
  then none else some σ'

/-- The walk of one body, given the walk of an inlined callee's body (`rec`, one inlining level
deeper).  `st` is the stack of gadgets being inlined, `σ` the formals' actual expressions, `π` the
placement. -/
def walkC (gs : GadgetEnv)
    (rec : List String → List (String × GExpr) → Option GExpr → Circ → Option Circ) :
    List String → List (String × GExpr) → Option GExpr → Circ → Option Circ
  | _, _, _, .skip => some .skip
  | _, σ, π, .X x => some (.X (placeW π (x.subst σ)))
  | _, σ, π, .H x => some (.H (placeW π (x.subst σ)))
  | _, σ, π, .CX a b => some (.CX (placeW π (a.subst σ)) (placeW π (b.subst σ)))
  | _, σ, π, .CCX a b c =>
      some (.CCX (placeW π (a.subst σ)) (placeW π (b.subst σ)) (placeW π (c.subst σ)))
  | _, σ, π, .Rz x k => some (.Rz (placeW π (x.subst σ)) (k.subst σ))
  | _, σ, π, .measure x r => some (.measure (placeW π (x.subst σ)) (r.subst σ))
  | _, _, _, .prim _ _ => none
  | st, σ, π, .ctrl x b => (walkC gs rec st σ π b).map (.ctrl (placeW π (x.subst σ)))
  | st, σ, π, .seq a b =>
      match walkC gs rec st σ π a, walkC gs rec st σ π b with
      | some a', some b' => some (.seq a' b')
      | _, _ => none
  | st, σ, π, .cif r b => (walkC gs rec st σ π b).map (.cif (r.subst σ))
  | st, σ, π, .cifPar v k s p b =>
      match bindV v σ π with
      | some σ' => (walkC gs rec st σ' π b).map (.cifPar v (k.subst σ) (s.subst σ') (p.subst σ'))
      | none => none
  | st, σ, π, .forRange v lo hi b =>
      match bindV v σ π with
      | some σ' => (walkC gs rec st σ' π b).map (.forRange v (lo.subst σ) (hi.subst σ))
      | none => none
  | st, σ, π, .forRangeH v lo hi b =>
      match bindV v σ π with
      | some σ' => (walkC gs rec st σ' π b).map (.forRangeH v (lo.subst σ) (hi.subst σ))
      | none => none
  | st, σ, π, .forRangeDown v hi b =>
      match bindV v σ π with
      | some σ' => (walkC gs rec st σ' π b).map (.forRangeDown v (hi.subst σ))
      | none => none
  | st, σ, π, .ite p a b =>
      match walkC gs rec st σ π a, walkC gs rec st σ π b with
      | some a', some b' => some (.ite (p.subst σ) a' b')
      | _, _ => none
  | st, σ, π, .embed o b =>
      match π with
      | none => (walkC gs rec st σ π b).map (.embed (o.subst σ))
      | some _ => walkC gs rec st σ (some (placeW π (.add (o.subst σ) (.var idxVar)))) b
  | st, σ, π, .call g args m =>
      match m with
      | .table _ => none
      | .gen x =>
          let actuals := args.map (fun e => e.subst σ)
          let x' := x.subst (σ.filter (fun q => q.1 != idxVar))
          if π.isNone && affine (.gen x') then some (.call g actuals (.gen x'))
          else if st.contains g then none
          else match gs.find g with
            | none => none
            | some d =>
                if d.params.length != actuals.length then none
                else rec (g :: st) (d.params.zip actuals) (some (placeW π x')) d.body

/-- The walk, at inlining depth `k`. -/
def walk (gs : GadgetEnv) : Nat → List String → List (String × GExpr) → Option GExpr → Circ →
    Option Circ
  | 0 => fun _ _ _ _ => none
  | k + 1 => walkC gs (walk gs k)

/-- Walk the gadget bodies. -/
def walkGadgets (gs : GadgetEnv) (k : Nat) : List GadgetDef → Option (List GadgetDef)
  | [] => some []
  | d :: ds =>
      match walk gs k [d.name] [] none d.body, walkGadgets gs k ds with
      | some b, some ds' => some ({ d with body := b } :: ds')
      | _, _ => none

/-- ★ **Map inlining of a file**: the gadgets, then the program body; unchanged when no call is
non-affinely placed.  The inlining depth is the number of gadgets plus one, enough for any
non-recursive mapped closure. -/
def mapInline (gs : GadgetEnv) (prog : Circ) : Option (GadgetEnv × Circ) :=
  if !(gs.any (fun d => needed d.body) || needed prog) then some (gs, prog)
  else
    let k := gs.length + 1
    match walkGadgets gs k gs, walk gs k [] [] none prog with
    | some gs', some p' => some (gs', p')
    | _, _ => none

end FormalRV.Descent.Passes.MapInline
