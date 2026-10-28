import FormalRV.QParamSpecPPM.GateDictionary.GateDictionary
import FormalRV.QParam.Elab

/-!
# Reusable source execution certificates

This module defines `At`, a reusable source execution certificate; elaboration and interpretation use
their standard implementations. A represented elaborated body has the same result in every reader
environment, which is the invariant needed when a loop elaborates with a bound index and later
interprets the result in the parent's environment (`lower_foldl`, `lower_foldr`). Every structural rule
constructs the parent execution pin: `At.seq`, `At.skip`, `At.h`, `At.embed`, `At.ite`, `At.forRange`,
`At.forRangeH`, `At.forRangeDown`, `At.call_id` and `At.call_placed`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SourceExecution

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam

/-- The elaboration environment and the later circuit-reader environment are distinct. -/
def At (gs : GadgetEnv) (fuel : Nat) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (off : Nat) (p : Circ) (C : BaseCom dim) : Prop :=
  ∀ reader, (elabAt gs ae fuel env p).toBaseCom ae dim reader off = some C

variable {gs : GadgetEnv} {fuel : Nat} {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat}
variable {p body a b : Circ} {A B C : BaseCom dim}

theorem At.source
    (h : At gs fuel ae dim env off p C) :
    PendingCompiler.SourceAt gs fuel ae dim env off p C := h env

theorem At.seq
    (ha : At gs fuel ae dim env off a A) (hb : At gs fuel ae dim env off b B) :
    At gs (fuel + 1) ae dim env off (.seq a b) (Com.useq A B) := by
  intro reader
  rw [elab_seq]
  simp only [Circ.toBaseCom, ha reader, hb reader]

theorem At.skip (gs : GadgetEnv) (fuel : Nat) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (off : Nat) : At gs (fuel + 1) ae dim env off .skip Com.cskip :=
  fun _ ↦ rfl

theorem At.h (gs : GadgetEnv) (fuel : Nat) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (off : Nat) (q : GExpr) :
    At gs (fuel + 1) ae dim env off (.H q)
      (Com.embedU (BaseUCom.H (off + q.eval env ae))) := fun _ ↦ rfl

theorem At.embed (shift : GExpr)
    (h : At gs fuel ae dim env (off + shift.eval env ae) body C) :
    At gs (fuel + 1) ae dim env off (.embed shift body) C := by
  intro reader
  rw [elab_embed]
  exact h reader

theorem At.ite (guard : GPred)
    (ha : At gs fuel ae dim env off a A) (hb : At gs fuel ae dim env off b B) :
    At gs (fuel + 1) ae dim env off (.ite guard a b)
      (if guard.eval env ae then A else B) := by
  intro reader
  cases hg : guard.eval env ae <;> simp [elabAt, Circ.instantiate, hg] <;>
    first | exact ha reader | exact hb reader

theorem lower_foldl (ae : ArrEnv) (dim : Nat) (reader : VarEnv) (off : Nat)
    (xs : List Nat) (p : Nat → Circ) (C : Nat → BaseCom dim)
    (h : ∀ k ∈ xs, (p k).toBaseCom ae dim reader off = some (C k))
    (seed : Circ) (S : BaseCom dim) (hs : seed.toBaseCom ae dim reader off = some S) :
    (xs.foldl (fun acc k ↦ .seq acc (p k)) seed).toBaseCom ae dim reader off =
      some (xs.foldl (fun acc k ↦ Com.useq acc (C k)) S) := by
  induction xs generalizing seed S with
  | nil => exact hs
  | cons k ks ih =>
    apply ih (fun j hj ↦ h j (List.mem_cons_of_mem k hj)) (.seq seed (p k))
      (Com.useq S (C k))
    simp only [Circ.toBaseCom, hs, h k (by simp)]

theorem lower_foldr (ae : ArrEnv) (dim : Nat) (reader : VarEnv) (off : Nat)
    (xs : List Nat) (p : Nat → Circ) (C : Nat → BaseCom dim)
    (h : ∀ k ∈ xs, (p k).toBaseCom ae dim reader off = some (C k)) :
    (xs.foldr (fun k acc ↦ Circ.seq (p k) acc) Circ.skip).toBaseCom ae dim reader off =
      some (xs.foldr (fun k acc ↦ Com.useq (C k) acc) Com.cskip) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldr_cons, Circ.toBaseCom, h k (by simp),
      ih (fun j hj ↦ h j (List.mem_cons_of_mem k hj))]

theorem At.forRange (v : String) (lo hi : GExpr)
    (C : Nat → BaseCom dim)
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      At gs fuel ae dim ((v, lo.eval env ae + k) :: env) off body (C k)) :
    At gs (fuel + 1) ae dim env off (.forRange v lo hi body)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun acc k ↦ Com.useq acc (C k)) Com.cskip) := by
  intro reader
  rw [elab_forRange]
  exact lower_foldl ae dim reader off _ _ C
    (fun k hk ↦ h k (List.mem_range.mp hk) reader) .skip Com.cskip rfl

theorem At.forRangeH (v : String) (lo hi : GExpr)
    (C : Nat → BaseCom dim)
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      At gs fuel ae dim ((v, lo.eval env ae + k) :: env) off body (C k)) :
    At gs (fuel + 1) ae dim env off (.forRangeH v lo hi body)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldr
        (fun k acc ↦ Com.useq (C k) acc) Com.cskip) := by
  intro reader
  rw [elab_forRangeH]
  exact lower_foldr ae dim reader off _ _ C
    (fun k hk ↦ h k (List.mem_range.mp hk) reader)

theorem At.forRangeDown (v : String) (hi : GExpr)
    (C : Nat → BaseCom dim)
    (h : ∀ k < hi.eval env ae, At gs fuel ae dim ((v, k) :: env) off body (C k)) :
    At gs (fuel + 1) ae dim env off (.forRangeDown v hi body)
      ((List.range (hi.eval env ae)).reverse.foldl
        (fun acc k ↦ Com.useq acc (C k)) Com.cskip) := by
  intro reader
  rw [elab_forRangeDown]
  exact lower_foldl ae dim reader off _ _ C
    (fun k hk ↦ h k (List.mem_range.mp (List.mem_reverse.mp hk)) reader) .skip Com.cskip rfl

/-- Lookup, forward direction, and the actual substituted body are pinned locally. Arity
validation belongs to the caller's syntax check, since the source elaborator itself uses zip. -/
theorem At.call_id {name : String} {g : GadgetDef}
    (args : List GExpr) (place : MapExpr) (hg : gs.find name = some g)
    (hf : isRev name = false) (hp : place.isId = true)
    (h : At gs fuel ae dim env off
      (g.body.substE (g.params.zip (args.map (fun e ↦ GExpr.lit (e.eval env ae))))) C) :
    At gs (fuel + 1) ae dim env off (.call name args place) C := by
  intro reader
  rw [elab_call_idM gs ae fuel env hg args hp hf]
  exact h reader

theorem At.call_placed {name : String} {g : GadgetDef}
    (args : List GExpr) (place : MapExpr) (body : Circ) (hg : gs.find name = some g)
    (hf : isRev name = false) (hp : place.isId = false)
    (hplace : Circ.place (place.freeze env ae)
      (g.body.substE (g.params.zip (args.map (fun e ↦ GExpr.lit (e.eval env ae))))) = some body)
    (h : At gs fuel ae dim env off body C) :
    At gs (fuel + 1) ae dim env off (.call name args place) C := by
  intro reader
  rw [elab_call_placed gs ae fuel env hg args hp hplace hf]
  exact h reader

#verify_clean At.source
#verify_clean At.seq
#verify_clean At.forRange
#verify_clean At.forRangeH
#verify_clean At.forRangeDown
#verify_clean At.call_id
#verify_clean At.call_placed

end FormalRV.QParamSpecPPM.SourceExecution
