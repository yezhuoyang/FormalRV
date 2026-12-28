import FormalRV.Descent.Passes.Allocation
import FormalRV.Descent.Passes.Interval

/-!
# P6 as a function, and why its output obeys the rules

`Allocation.lean` states the rules of P6 (`Alloc`) and proves the allocation theorem
(`Alloc.fits`).  A theorem about a relation says nothing until real output is shown to satisfy the
relation.  This module gives the allocator itself — the Lean twin of
`compiler/lib/prog_to_qppm/pass_alloc.ml`, with the loop pitch from the verified interval analysis
`boundOver` (`Interval.lean`), exactly as the production compiler computes it — and proves

* `alloc_mono`  — the cursor only moves forward;
* `alloc_shift` — a program's footprint does not depend on where it starts (every loop pitch is
  counted from the origin, so it is the same at every base);
* **`alloc_sound`** — every successful allocation is an `Alloc` derivation, hence (by
  `Alloc.fits`) claims pairwise-distinct resource sites.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM

/-- Where a loop body's footprint is counted. -/
def origin : Cursor := ⟨.lit 0, .lit 0⟩

/-- The allocator's own loop hygiene test. -/
def loopOK (κ : LoopKind) (v : String) (lo : GExpr) (σ : Cursor) : Bool :=
  !(lo.freeVars []).contains v && !(σ.anc.freeVars []).contains v &&
    !(σ.recd.freeVars []).contains v && (κ != .desc || lo == .lit 0)

/-- **P6.**  `none` exactly where the allocator refuses (an unbounded per-trip footprint, or a loop
binder captured by the lower bound or the incoming cursor). -/
def alloc : Cursor → Block → TmplIR → Option (QParamPPMAST × Cursor)
  | σ, pend, [] => some (blockAt σ pend)
  | σ, pend, .leaf ts :: rest => alloc σ (pend ++ ts) rest
  | σ, pend, .meas q k :: rest =>
      (alloc (blockAt σ pend).2 [] rest).map fun r =>
        (.app (blockAt σ pend).1 (.app (.meas q k) r.1), r.2)
  | σ, pend, .call g as m :: rest =>
      (alloc (blockAt σ pend).2 [] rest).map fun r =>
        (.app (blockAt σ pend).1 (.app (.call g as m) r.1), r.2)
  | σ, pend, .cond s b :: rest =>
      match alloc (blockAt σ pend).2 [] b with
      | none => none
      | some rb =>
          (alloc rb.2 [] rest).map fun r =>
            (.app (blockAt σ pend).1 (.app (.cond s rb.1) r.1), r.2)
  | σ, pend, .embed o b :: rest =>
      match alloc (blockAt σ pend).2 [] b with
      | none => none
      | some rb =>
          (alloc rb.2 [] rest).map fun r =>
            (.app (blockAt σ pend).1 (.app (.embed o rb.1) r.1), r.2)
  -- [A-Par]: the parity writes the cursor's record; the guarded body is laid past it.
  | σ, pend, .condPar v n s p b :: rest =>
      match alloc ⟨(blockAt σ pend).2.anc, .add (blockAt σ pend).2.recd (.lit 1)⟩ [] b with
      | none => none
      | some rb =>
          (alloc rb.2 [] rest).map fun r =>
            (.app (blockAt σ pend).1
              (.app (.app (.parityC v n s p (mAt (blockAt σ pend).2.recd 0))
                (.cond (mAt (blockAt σ pend).2.recd 0) rb.1)) r.1), r.2)
  | σ, pend, .ite p x y :: rest =>
      match alloc (blockAt σ pend).2 [] x, alloc (blockAt σ pend).2 [] y with
      | some rx, some ry =>
          (alloc ((blockAt σ pend).2.join rx.2 ry.2) [] rest).map fun r =>
            (.app (blockAt σ pend).1 (.app (.ite p rx.1 ry.1) r.1), r.2)
      | _, _ => none
  | σ, pend, .loop κ v lo hi b :: rest =>
      match alloc origin [] b with
      | none => none
      | some rf =>
          match boundOver v lo hi (foldE rf.2.anc), boundOver v lo hi (foldE rf.2.recd) with
          | some Wa, some Wm =>
              if loopOK κ v lo (blockAt σ pend).2 then
                match alloc ((blockAt σ pend).2.trip v lo Wa Wm) [] b with
                | none => none
                | some rb =>
                    (alloc ((blockAt σ pend).2.after lo hi Wa Wm) [] rest).map fun r =>
                      (.app (blockAt σ pend).1 (.app (loopNode κ v lo hi rb.1) r.1), r.2)
              else none
          | _, _ => none

/-! ## The footprint does not depend on the base -/

theorem blockAt_exit_eval (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (σ : Cursor) (ts : Block) :
    ((blockAt σ ts).2.get ρ).eval env aenv = (σ.get ρ).eval env aenv + Block.demand ts ρ := by
  cases ρ <;> simp [blockAt, Cursor.get, FormalRV.Core.Symbolic.NExpr.eval]

theorem join_eval (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (σ σx σy : Cursor) :
    ((σ.join σx σy).get ρ).eval env aenv =
      (σx.get ρ).eval env aenv + ((σy.get ρ).eval env aenv - (σ.get ρ).eval env aenv) := by
  cases ρ <;> simp [Cursor.join, Cursor.get, FormalRV.Core.Symbolic.NExpr.eval]

theorem after_eval (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (σ : Cursor) (lo hi Wa Wm : GExpr) :
    ((σ.after lo hi Wa Wm).get ρ).eval env aenv =
      (σ.get ρ).eval env aenv +
        (hi.eval env aenv - lo.eval env aenv) * (pitch ρ Wa Wm).eval env aenv := by
  cases ρ <;> simp [Cursor.after, Cursor.get, pitch, FormalRV.Core.Symbolic.NExpr.eval]

theorem origin_eval (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (origin.get ρ).eval env aenv = 0 := by
  cases ρ <;> rfl

/-- **A program's footprint is independent of its base.**  Two runs of the allocator on the same
program from two cursors end the same distance from where they started.  (Stated additively, so the
monus in the branch join needs no separate monotonicity fact.) -/
theorem alloc_shift : ∀ (V : TmplIR) (σa σb : Cursor) (pend : Block) (Ta Tb : QParamPPMAST)
    (σa' σb' : Cursor), alloc σa pend V = some (Ta, σa') → alloc σb pend V = some (Tb, σb') →
    ∀ (ρ : Res) (aenv : ArrEnv) (env : VarEnv),
      (σa'.get ρ).eval env aenv + (σb.get ρ).eval env aenv =
        (σb'.get ρ).eval env aenv + (σa.get ρ).eval env aenv
  | [], σa, σb, pend, Ta, Tb, σa', σb', ha, hb, ρ, aenv, env => by
      simp only [alloc, Option.some.injEq] at ha hb
      have ea := congrArg Prod.snd ha
      have eb := congrArg Prod.snd hb
      simp only at ea eb
      rw [← ea, ← eb, blockAt_exit_eval, blockAt_exit_eval]
      omega
  | .leaf ts :: rest, σa, σb, pend, Ta, Tb, σa', σb', ha, hb, ρ, aenv, env => by
      simp only [alloc] at ha hb
      exact alloc_shift rest σa σb (pend ++ ts) Ta Tb σa' σb' ha hb ρ aenv env
  | .meas q k :: rest, σa, σb, pend, Ta, Tb, σa', σb', ha, hb, ρ, aenv, env => by
      simp only [alloc, Option.map_eq_some_iff] at ha hb
      obtain ⟨ra, hra, hea⟩ := ha
      obtain ⟨rb, hrb, heb⟩ := hb
      simp only [Prod.mk.injEq] at hea heb
      obtain ⟨-, rfl⟩ := hea
      obtain ⟨-, rfl⟩ := heb
      have := alloc_shift rest _ _ [] _ _ _ _ hra hrb ρ aenv env
      rw [blockAt_exit_eval, blockAt_exit_eval] at this
      omega
  | .call g as m :: rest, σa, σb, pend, Ta, Tb, σa', σb', ha, hb, ρ, aenv, env => by
      simp only [alloc, Option.map_eq_some_iff] at ha hb
      obtain ⟨ra, hra, hea⟩ := ha
      obtain ⟨rb, hrb, heb⟩ := hb
      simp only [Prod.mk.injEq] at hea heb
      obtain ⟨-, rfl⟩ := hea
      obtain ⟨-, rfl⟩ := heb
      have := alloc_shift rest _ _ [] _ _ _ _ hra hrb ρ aenv env
      rw [blockAt_exit_eval, blockAt_exit_eval] at this
      omega
  | .cond s b :: rest, σa, σb, pend, Ta, Tb, σa', σb', ha, hb, ρ, aenv, env => by
      simp only [alloc] at ha hb
      cases hba : alloc (blockAt σa pend).2 [] b with
      | none => simp [hba] at ha
      | some ba =>
        cases hbb : alloc (blockAt σb pend).2 [] b with
        | none => simp [hbb] at hb
        | some bb =>
          simp only [hba, hbb, Option.map_eq_some_iff] at ha hb
          obtain ⟨ra, hra, hea⟩ := ha
          obtain ⟨rb, hrb, heb⟩ := hb
          simp only [Prod.mk.injEq] at hea heb
          obtain ⟨-, rfl⟩ := hea
          obtain ⟨-, rfl⟩ := heb
          have h1 := alloc_shift b _ _ [] _ _ ba.2 bb.2 hba hbb ρ aenv env
          have h2 := alloc_shift rest _ _ [] _ _ _ _ hra hrb ρ aenv env
          rw [blockAt_exit_eval, blockAt_exit_eval] at h1
          omega
  | .embed o b :: rest, σa, σb, pend, Ta, Tb, σa', σb', ha, hb, ρ, aenv, env => by
      simp only [alloc] at ha hb
      cases hba : alloc (blockAt σa pend).2 [] b with
      | none => simp [hba] at ha
      | some ba =>
        cases hbb : alloc (blockAt σb pend).2 [] b with
        | none => simp [hbb] at hb
        | some bb =>
          simp only [hba, hbb, Option.map_eq_some_iff] at ha hb
          obtain ⟨ra, hra, hea⟩ := ha
          obtain ⟨rb, hrb, heb⟩ := hb
          simp only [Prod.mk.injEq] at hea heb
          obtain ⟨-, rfl⟩ := hea
          obtain ⟨-, rfl⟩ := heb
          have h1 := alloc_shift b _ _ [] _ _ ba.2 bb.2 hba hbb ρ aenv env
          have h2 := alloc_shift rest _ _ [] _ _ _ _ hra hrb ρ aenv env
          rw [blockAt_exit_eval, blockAt_exit_eval] at h1
          omega
  | .condPar v n s q b :: rest, σa, σb, pend, Ta, Tb, σa', σb', ha, hb, ρ, aenv, env => by
      simp only [alloc] at ha hb
      cases hba : alloc ⟨(blockAt σa pend).2.anc, .add (blockAt σa pend).2.recd (.lit 1)⟩ [] b with
      | none => simp [hba] at ha
      | some ba =>
        cases hbb : alloc ⟨(blockAt σb pend).2.anc, .add (blockAt σb pend).2.recd (.lit 1)⟩
          [] b with
        | none => simp [hbb] at hb
        | some bb =>
          simp only [hba, hbb, Option.map_eq_some_iff] at ha hb
          obtain ⟨ra, hra, hea⟩ := ha
          obtain ⟨rb, hrb, heb⟩ := hb
          simp only [Prod.mk.injEq] at hea heb
          obtain ⟨-, rfl⟩ := hea
          obtain ⟨-, rfl⟩ := heb
          have h1 := alloc_shift b _ _ [] _ _ ba.2 bb.2 hba hbb ρ aenv env
          have h2 := alloc_shift rest _ _ [] _ _ _ _ hra hrb ρ aenv env
          have key : ∀ σ : Cursor, ((⟨σ.anc, .add σ.recd (.lit 1)⟩ : Cursor).get ρ).eval env aenv
              = (σ.get ρ).eval env aenv + (if ρ = .recd then 1 else 0) := by
            intro σ; cases ρ <;> simp [Cursor.get, FormalRV.Core.Symbolic.NExpr.eval]
          rw [key, key, blockAt_exit_eval, blockAt_exit_eval] at h1
          omega
  | .ite p x y :: rest, σa, σb, pend, Ta, Tb, σa', σb', ha, hb, ρ, aenv, env => by
      simp only [alloc] at ha hb
      cases hxa : alloc (blockAt σa pend).2 [] x with
      | none => simp [hxa] at ha
      | some xa =>
      cases hya : alloc (blockAt σa pend).2 [] y with
      | none => simp [hxa, hya] at ha
      | some ya =>
      cases hxb : alloc (blockAt σb pend).2 [] x with
      | none => simp [hxb] at hb
      | some xb =>
      cases hyb : alloc (blockAt σb pend).2 [] y with
      | none => simp [hxb, hyb] at hb
      | some yb =>
        simp only [hxa, hya, hxb, hyb, Option.map_eq_some_iff] at ha hb
        obtain ⟨ra, hra, hea⟩ := ha
        obtain ⟨rb, hrb, heb⟩ := hb
        simp only [Prod.mk.injEq] at hea heb
        obtain ⟨-, rfl⟩ := hea
        obtain ⟨-, rfl⟩ := heb
        have hx := alloc_shift x _ _ [] _ _ xa.2 xb.2 hxa hxb ρ aenv env
        have hy := alloc_shift y _ _ [] _ _ ya.2 yb.2 hya hyb ρ aenv env
        have hr := alloc_shift rest _ _ [] _ _ _ _ hra hrb ρ aenv env
        rw [join_eval, join_eval] at hr
        simp only [blockAt_exit_eval] at hx hy hr
        omega
  | .loop κ v lo hi b :: rest, σa, σb, pend, Ta, Tb, σa', σb', ha, hb, ρ, aenv, env => by
      simp only [alloc] at ha hb
      cases hf : alloc origin [] b with
      | none => simp [hf] at ha
      | some rf =>
      cases hWa : boundOver v lo hi (foldE rf.2.anc) with
      | none => simp [hf, hWa] at ha
      | some Wa =>
      cases hWm : boundOver v lo hi (foldE rf.2.recd) with
      | none => simp [hf, hWa, hWm] at ha
      | some Wm =>
        simp only [hf, hWa, hWm] at ha hb
        split at ha
        · split at hb
          · cases hta : alloc ((blockAt σa pend).2.trip v lo Wa Wm) [] b with
            | none => simp [hta] at ha
            | some ta =>
            cases htb : alloc ((blockAt σb pend).2.trip v lo Wa Wm) [] b with
            | none => simp [htb] at hb
            | some tb =>
              simp only [hta, htb, Option.map_eq_some_iff] at ha hb
              obtain ⟨ra, hra, hea⟩ := ha
              obtain ⟨rb, hrb, heb⟩ := hb
              simp only [Prod.mk.injEq] at hea heb
              obtain ⟨-, rfl⟩ := hea
              obtain ⟨-, rfl⟩ := heb
              have hr := alloc_shift rest _ _ [] _ _ _ _ hra hrb ρ aenv env
              rw [after_eval, after_eval, blockAt_exit_eval, blockAt_exit_eval] at hr
              generalize (hi.eval env aenv - lo.eval env aenv) * (pitch ρ Wa Wm).eval env aenv = t
                at hr
              omega
          · simp at hb
        · simp at ha

/-! ## The allocator follows the rules -/

/-- Trip `k` of a loop starts `k` pitches past the loop's base. -/
theorem trip_eval (ρ : Res) (aenv : ArrEnv) (env : VarEnv) (σ : Cursor) (v : String)
    (lo Wa Wm : GExpr) (k : Nat) (hσ : v ∉ (σ.get ρ).freeVars [])
    (hW : v ∉ (pitch ρ Wa Wm).freeVars []) (hlo : v ∉ lo.freeVars []) :
    ((σ.trip v lo Wa Wm).get ρ).eval ((v, lo.eval env aenv + k) :: env) aenv =
      (σ.get ρ).eval env aenv + k * (pitch ρ Wa Wm).eval env aenv := by
  have e1 := FormalRV.QParam.EmbedMap.eval_cons_notFree _ v (lo.eval env aenv + k) env aenv hσ
  have e2 := FormalRV.QParam.EmbedMap.eval_cons_notFree _ v (lo.eval env aenv + k) env aenv hW
  have e3 := FormalRV.QParam.EmbedMap.eval_cons_notFree _ v (lo.eval env aenv + k) env aenv hlo
  have hg : (σ.trip v lo Wa Wm).get ρ =
      .add (σ.get ρ) (.mul (.sub (.var v) lo) (pitch ρ Wa Wm)) := by
    cases ρ <;> rfl
  rw [hg]
  simp only [FormalRV.Core.Symbolic.NExpr.eval] at e1 e2 e3 ⊢
  rw [e1, e2, e3]
  simp

theorem not_mem_of_contains_false {xs : List String} {v : String}
    (h : xs.contains v = false) : v ∉ xs := by
  intro hm
  have : xs.contains v = true := List.contains_iff_mem.2 hm
  simp_all

/-- **Every successful allocation is an `Alloc` derivation.**  So the allocation theorem
`Alloc.fits` holds of real allocator output, not only of hand-built derivations. -/
theorem alloc_sound : ∀ (V : TmplIR) (σ : Cursor) (pend : Block) (T : QParamPPMAST) (σ' : Cursor),
    alloc σ pend V = some (T, σ') → Alloc σ pend V T σ'
  | [], σ, pend, T, σ', h => by
      simp only [alloc, Option.some.injEq] at h
      exact .done h
  | .leaf ts :: rest, σ, pend, T, σ', h => by
      simp only [alloc] at h
      exact .leaf (alloc_sound rest σ (pend ++ ts) T σ' h)
  | .meas q k :: rest, σ, pend, T, σ', h => by
      simp only [alloc, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .meas rfl (alloc_sound rest _ [] _ _ hr)
  | .call g as m :: rest, σ, pend, T, σ', h => by
      simp only [alloc, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .call rfl (alloc_sound rest _ [] _ _ hr)
  | .cond s b :: rest, σ, pend, T, σ', h => by
      simp only [alloc] at h
      cases hb : alloc (blockAt σ pend).2 [] b with
      | none => simp [hb] at h
      | some rb =>
        simp only [hb, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .cond rfl (alloc_sound b _ [] _ _ hb) (alloc_sound rest _ [] _ _ hr)
  | .embed o b :: rest, σ, pend, T, σ', h => by
      simp only [alloc] at h
      cases hb : alloc (blockAt σ pend).2 [] b with
      | none => simp [hb] at h
      | some rb =>
        simp only [hb, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .embed rfl (alloc_sound b _ [] _ _ hb) (alloc_sound rest _ [] _ _ hr)
  | .condPar v n s q b :: rest, σ, pend, T, σ', h => by
      simp only [alloc] at h
      cases hb : alloc ⟨(blockAt σ pend).2.anc, .add (blockAt σ pend).2.recd (.lit 1)⟩ [] b with
      | none => simp [hb] at h
      | some rb =>
        simp only [hb, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .condPar rfl (alloc_sound b _ [] _ _ hb) (alloc_sound rest _ [] _ _ hr)
  | .ite p x y :: rest, σ, pend, T, σ', h => by
      simp only [alloc] at h
      cases hx : alloc (blockAt σ pend).2 [] x with
      | none => simp [hx] at h
      | some rx =>
      cases hy : alloc (blockAt σ pend).2 [] y with
      | none => simp [hx, hy] at h
      | some ry =>
        simp only [hx, hy, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .ite rfl (alloc_sound x _ [] _ _ hx) (alloc_sound y _ [] _ _ hy)
          (alloc_sound rest _ [] _ _ hr)
  | .loop κ v lo hi b :: rest, σ, pend, T, σ', h => by
      simp only [alloc] at h
      cases hf : alloc origin [] b with
      | none => simp [hf] at h
      | some rf =>
      cases hWa : boundOver v lo hi (foldE rf.2.anc) with
      | none => simp [hf, hWa] at h
      | some Wa =>
      cases hWm : boundOver v lo hi (foldE rf.2.recd) with
      | none => simp [hf, hWa, hWm] at h
      | some Wm =>
        simp only [hf, hWa, hWm] at h
        split at h
        · rename_i hok
          cases ht : alloc ((blockAt σ pend).2.trip v lo Wa Wm) [] b with
          | none => simp [ht] at h
          | some rt =>
            simp only [ht, Option.map_eq_some_iff] at h
            obtain ⟨r, hr, he⟩ := h
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            simp only [loopOK, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
              bne_iff_ne, ne_eq, beq_iff_eq] at hok
            obtain ⟨⟨⟨hlo, hσa⟩, hσm⟩, hdesc⟩ := hok
            have hlo' := not_mem_of_contains_false hlo
            have hσa' := not_mem_of_contains_false hσa
            have hσm' := not_mem_of_contains_false hσm
            have hWa' := (boundOver_spec hWa).1
            have hWm' := (boundOver_spec hWm).1
            refine .loop rfl ?_ hlo' hσa' hσm' hWa' hWm' (alloc_sound b _ [] _ _ ht) ?_
              (alloc_sound rest _ [] _ _ hr)
            · intro hk
              rcases hdesc with hd | hd
              · exact absurd hk hd
              · exact hd
            · intro ρ aenv env k hk
              have hσfree : v ∉ ((blockAt σ pend).2.get ρ).freeVars [] := by
                cases ρ <;> assumption
              have hWfree : v ∉ (pitch ρ Wa Wm).freeVars [] := by cases ρ <;> assumption
              have hs := alloc_shift b _ _ [] _ _ _ _ ht hf ρ aenv
                ((v, lo.eval env aenv + k) :: env)
              rw [origin_eval, trip_eval ρ aenv env _ v lo Wa Wm k hσfree hWfree hlo'] at hs
              have hbound : (rf.2.get ρ).eval ((v, lo.eval env aenv + k) :: env) aenv ≤
                  (pitch ρ Wa Wm).eval env aenv := by
                cases ρ with
                | anc =>
                    have := (boundOver_spec hWa).2 env aenv k hk
                    rwa [foldE_eval] at this
                | recd =>
                    have := (boundOver_spec hWm).2 env aenv k hk
                    rwa [foldE_eval] at this
              rw [Nat.succ_mul]
              simp only [blockAt] at hs hbound ⊢
              omega
        · simp at h

/-- The allocation theorem, for the allocator's own output. -/
theorem alloc_fits {σ : Cursor} {pend : Block} {V : TmplIR} {T : QParamPPMAST} {σ' : Cursor}
    (h : alloc σ pend V = some (T, σ')) (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    Fits (claims ρ aenv T env) ((σ.get ρ).eval env aenv) ((σ'.get ρ).eval env aenv) :=
  ((alloc_sound V σ pend T σ' h).fits ρ aenv env).1

/-! ## P6 ∘ P5 ∘ P4 ∘ P3 -/

/-- **The front end below elaboration**, as the composition of its four passes. -/
def compile (c : Circ) : Option QParamPPMAST :=
  (dict c).bind fun R => (alloc origin [] (selectIR (merge R))).map Prod.fst

/-- **Every body the pass chain compiles claims distinct resources**: in every execution, at
every parameter point, no ancilla site is prepared twice and no outcome record is written twice. -/
theorem compile_no_reuse {c : Circ} {T : QParamPPMAST} (h : compile c = some T)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv T env).Nodup := by
  simp only [compile, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨R, -, ⟨T', σ'⟩, ha, rfl⟩ := h
  exact (alloc_fits ha ρ aenv env).1

end FormalRV.Descent.Passes
