import FormalRV.Descent.Passes.AllocFunction

/-!
# The pass chain, in a form the kernel can run

`alloc` recurses into a loop body found inside the head of its list argument; Lean compiles that
by well-founded recursion, which the kernel does not reduce — so no `decide`/`qppm_kernel_rfl`
could ever check an artifact against it.  `allocL`/`allocI` compute the same function by mutual
STRUCTURAL recursion over `List (Item Block)` and `Item Block`; `allocL_eq` proves them equal to
`alloc`, so every theorem about `alloc` transfers, and `compileK = compile`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

mutual
/-- P6 over a body, structurally. -/
def allocL : Cursor → Block → TmplIR → Option (QParamPPMAST × Cursor)
  | σ, pend, [] => some (blockAt σ pend)
  | σ, pend, it :: rest =>
      match it with
      | .leaf ts => allocL σ (pend ++ ts) rest
      | _ =>
          match allocI (blockAt σ pend).2 it with
          | none => none
          | some r₁ =>
              (allocL r₁.2 [] rest).map fun r =>
                (.app (blockAt σ pend).1 (.app r₁.1 r.1), r.2)

/-- P6 at one barrier, from the cursor after the open run was laid. -/
def allocI : Cursor → Item Block → Option (QParamPPMAST × Cursor)
  | _, .leaf _ => none
  | σ, .meas q k => some (.meas q k, σ)
  | σ, .call g as m => some (.call g as m, σ)
  | σ, .cond s b => (allocL σ [] b).map fun r => (.cond s r.1, r.2)
  | σ, .embed o b => (allocL σ [] b).map fun r => (.embed o r.1, r.2)
  -- [A-Par]: the parity writes the cursor's record; the guarded body is laid past it.
  | σ, .condPar v n s p b =>
      (allocL ⟨σ.anc, .add σ.recd (.lit 1)⟩ [] b).map fun r =>
        (.app (.parityC v n s p (mAt σ.recd 0)) (.cond (mAt σ.recd 0) r.1), r.2)
  | σ, .ite p x y =>
      match allocL σ [] x, allocL σ [] y with
      | some rx, some ry => some (.ite p rx.1 ry.1, σ.join rx.2 ry.2)
      | _, _ => none
  | σ, .loop κ v lo hi b =>
      match allocL origin [] b with
      | none => none
      | some rf =>
          match boundOver v lo hi (foldE rf.2.anc), boundOver v lo hi (foldE rf.2.recd) with
          | some Wa, some Wm =>
              if loopOK κ v lo σ then
                (allocL (σ.trip v lo Wa Wm) [] b).map fun rb =>
                  (loopNode κ v lo hi rb.1, σ.after lo hi Wa Wm)
              else none
          | _, _ => none
end

/-- ★ **The structural allocator is the allocator.** -/
theorem allocL_eq : ∀ (V : TmplIR) (σ : Cursor) (pend : Block), allocL σ pend V = alloc σ pend V
  | [], σ, pend => by simp [allocL, alloc]
  | .leaf ts :: rest, σ, pend => by
      simp only [allocL, alloc]
      exact allocL_eq rest σ (pend ++ ts)
  | .meas q k :: rest, σ, pend => by
      simp only [allocL, allocI, alloc, allocL_eq rest]
  | .call g as m :: rest, σ, pend => by
      simp only [allocL, allocI, alloc, allocL_eq rest]
  | .cond s b :: rest, σ, pend => by
      simp only [allocL, allocI, alloc, allocL_eq b, allocL_eq rest]
      cases alloc (blockAt σ pend).2 [] b <;> rfl
  | .embed o b :: rest, σ, pend => by
      simp only [allocL, allocI, alloc, allocL_eq b, allocL_eq rest]
      cases alloc (blockAt σ pend).2 [] b <;> rfl
  | .condPar v n s p b :: rest, σ, pend => by
      simp only [allocL, allocI, alloc, allocL_eq b, allocL_eq rest]
      cases alloc ⟨(blockAt σ pend).2.anc, .add (blockAt σ pend).2.recd (.lit 1)⟩ [] b <;> rfl
  | .ite p x y :: rest, σ, pend => by
      simp only [allocL, allocI, alloc, allocL_eq x, allocL_eq y, allocL_eq rest]
      cases alloc (blockAt σ pend).2 [] x <;> cases alloc (blockAt σ pend).2 [] y <;> rfl
  | .loop κ v lo hi b :: rest, σ, pend => by
      simp only [allocL, allocI, alloc, allocL_eq b, allocL_eq rest]
      cases alloc origin [] b with
      | none => rfl
      | some rf =>
        cases h₁ : boundOver v lo hi (foldE rf.2.anc) with
        | none => simp [h₁]
        | some Wa =>
          cases h₂ : boundOver v lo hi (foldE rf.2.recd) with
          | none => simp [h₁, h₂]
          | some Wm =>
            cases hok : loopOK κ v lo (blockAt σ pend).2 with
            | false => simp [h₁, h₂]
            | true =>
              simp only [h₁, h₂, if_true]
              cases alloc ((blockAt σ pend).2.trip v lo Wa Wm) [] b <;> rfl

/-- **The pass chain, kernel-evaluable.** -/
def compileK (c : Circ) : Option QParamPPMAST :=
  (dict c).bind fun R => (allocL origin [] (selectIR (merge R))).map Prod.fst

theorem compileK_eq (c : Circ) : compileK c = compile c := by
  simp only [compileK, compile, allocL_eq]

end FormalRV.Descent.Passes
