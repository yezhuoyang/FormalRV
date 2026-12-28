import FormalRV.QParamSpec.Basis.CostAlgebra

/-!
# Cost of an elaborated program, piece by piece

`Circ.cost?` of an elaborated program is one evaluation, and at a concrete point the kernel may not
finish it within its limits of memory and time. This module cuts the elaboration along its own
structure so that each part is priced by a separate evaluation. `pieces` lists the parts: a sequence
splits, an ascending loop unrolls, and a call to a gadget named in `opened` is replaced by its body.
`costN?_of_pieces` proves that the program costs the sum of its parts, and `cost?_of_pieces` is the
form a concrete point uses, with one hypothesis per part.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisCostPieces

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_add_eq cost_seq)

/-- A part of an elaboration: the fuel left, the environment, and the term still to elaborate. -/
abbrev Piece : Type := Nat × VarEnv × Circ

/-- Whether `c` reaches a call to a gadget named in `opened` through sequences and ascending loops
    alone. A term that does not is kept whole. -/
def splits (opened : List String) : Circ → Bool
  | .call n _ _ => opened.contains n
  | .seq a b => splits opened a || splits opened b
  | .forRange _ _ _ b => splits opened b
  | _ => false

/-- The parts of the elaboration of `c` at fuel `f` in `env`, to depth `d`. A sequence that
    `splits` gives the parts of its two sides, an ascending loop whose body `splits` gives the parts
    of each trip, and a forward call at the identity placement to a gadget named in `opened` gives
    the parts of its body with the arguments substituted. Everything else is one part. -/
def pieces (genv : GadgetEnv) (aenv : ArrEnv) (opened : List String) :
    Nat → Nat → VarEnv → Circ → List Piece
  | d + 1, f + 1, env, .seq a b =>
      if splits opened (.seq a b) then
        pieces genv aenv opened d f env a ++ pieces genv aenv opened d f env b
      else [(f + 1, env, .seq a b)]
  | d + 1, f + 1, env, .forRange v lo hi b =>
      if splits opened b then
        (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
          (fun k => pieces genv aenv opened d f ((v, lo.eval env aenv + k) :: env) b)
      else [(f + 1, env, .forRange v lo hi b)]
  | d + 1, f + 1, env, .call n args m =>
      match opened.contains n && !isRev n && m.isId, genv.find n with
      | true, some gd =>
          pieces genv aenv opened d f env
            (gd.body.substE (gd.params.zip
            (args.map (fun (e : GExpr) => GExpr.lit (e.eval env aenv)))))
      | _, _ => [(f + 1, env, .call n args m)]
  | _, f, env, c => [(f, env, c)]

/-- The cost of one part: its term elaborated, then priced under `n` controls. -/
def pieceCost (genv : GadgetEnv) (aenv : ArrEnv) (cenv : VarEnv) (n : Nat) (p : Piece) :
    Option Cost :=
  (elabAt genv aenv p.1 p.2.1 p.2.2).costN? n cenv aenv

/-- The sum of a list of costs, key by key. -/
def total (vs : List Cost) : Cost :=
  { t := (vs.map Cost.t).sum, toff := (vs.map Cost.toff).sum, cliff := (vs.map Cost.cliff).sum,
    rot := (vs.map Cost.rot).sum, meas := (vs.map Cost.meas).sum }

theorem total_singleton (v : Cost) : total [v] = v := by
  cases v
  simp [total]

theorem total_append (v w : List Cost) : total (v ++ w) = total v + total w := by
  simp [total, cost_add_eq, List.map_append, List.sum_append]

/-- A term kept whole costs what its one part costs. -/
private theorem cost_of_one_piece {genv : GadgetEnv} {aenv : ArrEnv} {cenv : VarEnv} {n : Nat}
    (f : Nat) (env : VarEnv) (c : Circ) (vs : List Cost)
    (h : [((f, env, c) : Piece)].map (pieceCost genv aenv cenv n) = vs.map some) :
    (elabAt genv aenv f env c).costN? n cenv aenv = some (total vs) := by
  cases vs with
  | nil => simp at h
  | cons v vs =>
    cases vs with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      rw [total_singleton]
      exact h
    | cons w ws => simp at h

/-- An unrolled ascending loop costs the sum of the parts of its trips. -/
private theorem cost_of_unrolled {aenv : ArrEnv} {cenv : VarEnv} {n : Nat}
    (pc : Piece → Option Cost) (g : Nat → Circ) (F : Nat → List Piece)
    (hk : ∀ (k : Nat) (vs : List Cost), (F k).map pc = vs.map some →
      (g k).costN? n cenv aenv = some (total vs)) :
    ∀ (N : Nat) (vs : List Cost), ((List.range N).flatMap F).map pc = vs.map some →
      (unrollAsc g N).costN? n cenv aenv = some (total vs) := by
  intro N
  induction N with
  | zero =>
    intro vs h
    have hv : vs = [] := by simpa using h.symm
    subst hv
    rfl
  | succ N ihN =>
    intro vs h
    rw [List.range_succ, List.flatMap_append, List.map_append] at h
    obtain ⟨v1, v2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h.symm
    rw [FormalRV.QParam.unrollAsc_succ, total_append]
    refine cost_seq (ihN v1 h1.symm) (hk N v2 ?_)
    simpa using h2.symm

/-- **A program costs the sum of its parts.** If the parts of the elaboration of `c` cost `vs`, in
    order, the elaborated `c` costs their total. -/
theorem costN?_of_pieces (genv : GadgetEnv) (aenv : ArrEnv) (opened : List String) (cenv : VarEnv)
    (n : Nat) : ∀ (d f : Nat) (env : VarEnv) (c : Circ) (vs : List Cost),
    (pieces genv aenv opened d f env c).map (pieceCost genv aenv cenv n) = vs.map some →
    (elabAt genv aenv f env c).costN? n cenv aenv = some (total vs) := by
  intro d
  induction d with
  | zero =>
    intro f env c vs h
    exact cost_of_one_piece f env c vs h
  | succ d ih =>
    intro f env c vs h
    cases f with
    | zero => exact cost_of_one_piece 0 env c vs h
    | succ f =>
      cases c with
      | seq a b =>
        by_cases hs : splits opened (.seq a b) = true
        · have hp : pieces genv aenv opened (d + 1) (f + 1) env (.seq a b)
              = pieces genv aenv opened d f env a ++ pieces genv aenv opened d f env b := by
            simp [pieces, hs]
          rw [hp, List.map_append] at h
          obtain ⟨v1, v2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h.symm
          rw [total_append]
          exact cost_seq (ih f env a v1 h1.symm) (ih f env b v2 h2.symm)
        · have hp : pieces genv aenv opened (d + 1) (f + 1) env (.seq a b)
              = [(f + 1, env, .seq a b)] := by
            simp [pieces, hs]
          rw [hp] at h
          exact cost_of_one_piece (f + 1) env _ vs h
      | forRange v lo hi b =>
        by_cases hs : splits opened b = true
        · have hp : pieces genv aenv opened (d + 1) (f + 1) env (.forRange v lo hi b)
              = (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
                  (fun k => pieces genv aenv opened d f ((v, lo.eval env aenv + k) :: env) b) := by
            simp [pieces, hs]
          rw [hp] at h
          rw [FormalRV.QParam.elab_forRange]
          exact cost_of_unrolled (pieceCost genv aenv cenv n) _ _
            (fun k ws hw => ih f ((v, lo.eval env aenv + k) :: env) b ws hw) _ vs h
        · have hp : pieces genv aenv opened (d + 1) (f + 1) env (.forRange v lo hi b)
              = [(f + 1, env, .forRange v lo hi b)] := by
            simp [pieces, hs]
          rw [hp] at h
          exact cost_of_one_piece (f + 1) env _ vs h
      | call nm args m =>
        cases hc : (opened.contains nm && !isRev nm && m.isId) with
        | false =>
          have hp : pieces genv aenv opened (d + 1) (f + 1) env (.call nm args m)
              = [(f + 1, env, .call nm args m)] := by
            show (match opened.contains nm && !isRev nm && m.isId, genv.find nm with
              | true, some gd =>
                  pieces genv aenv opened d f env
                    (gd.body.substE
                      (gd.params.zip (args.map (fun (e : GExpr) => GExpr.lit (e.eval env aenv)))))
              | _, _ => [(f + 1, env, .call nm args m)]) = _
            rw [hc]
          rw [hp] at h
          exact cost_of_one_piece (f + 1) env _ vs h
        | true =>
          cases hfind : genv.find nm with
          | none =>
            have hp : pieces genv aenv opened (d + 1) (f + 1) env (.call nm args m)
                = [(f + 1, env, .call nm args m)] := by
              show (match opened.contains nm && !isRev nm && m.isId, genv.find nm with
                | true, some gd =>
                      pieces genv aenv opened d f env
                        (gd.body.substE
                          (gd.params.zip (args.map
                          (fun (e : GExpr) => GExpr.lit (e.eval env aenv)))))
                | _, _ => [(f + 1, env, .call nm args m)]) = _
              rw [hc, hfind]
            rw [hp] at h
            exact cost_of_one_piece (f + 1) env _ vs h
          | some gd =>
            have hp : pieces genv aenv opened (d + 1) (f + 1) env (.call nm args m)
                = pieces genv aenv opened d f env
                    (gd.body.substE
                      (gd.params.zip (args.map
                      (fun (e : GExpr) => GExpr.lit (e.eval env aenv))))) := by
              show (match opened.contains nm && !isRev nm && m.isId, genv.find nm with
                | true, some gd =>
                      pieces genv aenv opened d f env
                        (gd.body.substE
                          (gd.params.zip (args.map
                          (fun (e : GExpr) => GExpr.lit (e.eval env aenv)))))
                | _, _ => [(f + 1, env, .call nm args m)]) = _
              rw [hc, hfind]
            rw [hp] at h
            have hr : isRev nm = false := by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
              exact hc.1.2
            have hm : m.isId = true := by
              simp only [Bool.and_eq_true] at hc
              exact hc.2
            rw [FormalRV.QParam.elab_call_idM genv aenv f env hfind args hm hr]
            exact ih f env _ vs h
      | _ => exact cost_of_one_piece (f + 1) env _ vs h

/-- **The form a concrete point uses.** The parts are as many as the costs `vs`, and part `i`
    costs `vs[i]`: one hypothesis per part, so each part is a separate evaluation. -/
theorem cost?_of_pieces {genv : GadgetEnv} {aenv : ArrEnv} (opened : List String) (d : Nat)
    {cenv : VarEnv} {f : Nat} {env : VarEnv} {c : Circ} (vs : List Cost)
    (hlen : (pieces genv aenv opened d f env c).length = vs.length)
    (h : ∀ i, i < vs.length →
      pieceCost genv aenv cenv 0 ((pieces genv aenv opened d f env c).getD i (0, [], .skip))
        = some (vs.getD i {})) :
    Circ.cost? cenv aenv (elabAt genv aenv f env c) = some (total vs) := by
  refine costN?_of_pieces genv aenv opened cenv 0 d f env c vs ?_
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi : i < vs.length := by simpa using h2
    have hi' : i < (pieces genv aenv opened d f env c).length := by simpa using h1
    have hpi := h i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hi, Option.getD_some] at hpi
    simpa using hpi

end FormalRV.QParamSpec.BasisCostPieces
