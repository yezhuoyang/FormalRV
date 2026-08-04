/-
  FormalRV.Shor.ProgramAdapters.DenoteCongruence — **CONGRUENCE LAWS FOR `Circ.denote`.**

  Split out of `Gidney2025/Program/Loop2/ShippedCallSite.lean`.  Nothing here mentions Gidney-2025: these
  are laws about `List.foldl` and about two `Circ` constructors, and any column may use them.

  ⚠ The two body congruences that used to sit beside these (`loadConstBodyG_denote_congr`,
  `prepMaskedPBodyG_denote_congr`) are NOT general — they name gadget bodies defined in
  `Gidney2025/Program/Inline.lean` — so they live in `Gidney2025/Program/Loop2/BodyCongruence.lean`.
-/
import FormalRV.Shor.Program.GateLang
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.DenoteCongruence

open FormalRV.Shor.Program.GateLang

/-! ## §1. A fold over pointwise-equal steps -/

/-- ★★★ **THE FOLD LAW.**  Two `foldl`s with step functions that agree on every element of the list
    agree.  ⚠ Stated with the accumulator generalised, or the induction does not go through. -/
theorem foldl_congr_step {α : Type} (F G : α → Nat → α) :
    ∀ (l : List Nat), (∀ k ∈ l, ∀ a, F a k = G a k) →
      ∀ a, l.foldl F a = l.foldl G a := by
  intro l
  induction l with
  | nil => intro _ a; rfl
  | cons k ks ih =>
      intro h a
      show ks.foldl F (F a k) = ks.foldl G (G a k)
      rw [h k List.mem_cons_self a]
      exact ih (fun j hj => h j (List.mem_cons_of_mem k hj)) (G a k)

/-! ## §3. ★★★★★ THE STRUCTURAL CONGRUENCES — `seq` and `embed`

`gLoop2StepInlined` is `seq (embed dlogE stage₁) (embed dlogE stage₂)`, so lifting §2 to the whole
step needs only that `denote` respects pointwise-equal denotations under those two constructors. -/

/-- ★★★ `seq` is congruent in both factors. -/
theorem denote_seq_congr (env : VarEnv) (aenv : ArrEnv) (a a' b b' : Circ)
    (ha : ∀ x, Circ.denote env aenv a x = Circ.denote env aenv a' x)
    (hb : ∀ x, Circ.denote env aenv b x = Circ.denote env aenv b' x)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.seq a b) s = Circ.denote env aenv (Circ.seq a' b') s := by
  show Circ.denote env aenv b (Circ.denote env aenv a s)
      = Circ.denote env aenv b' (Circ.denote env aenv a' s)
  rw [ha s, hb (Circ.denote env aenv a' s)]

/-- ★★★ `embed` is congruent in its body — the offset is untouched. -/
theorem denote_embed_congr (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (b b' : Circ)
    (hb : ∀ x, Circ.denote env aenv b x = Circ.denote env aenv b' x)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.embed o b) s = Circ.denote env aenv (Circ.embed o b') s := by
  show (fun i => if o.eval env aenv ≤ i then
          (Circ.denote env aenv b (fun j => s.1 (j + o.eval env aenv), s.2)).1
            (i - o.eval env aenv)
        else s.1 i,
        (Circ.denote env aenv b (fun j => s.1 (j + o.eval env aenv), s.2)).2) = _
  rw [hb (fun j => s.1 (j + o.eval env aenv), s.2)]
  rfl

/-! ## Verifier gate -/

#verify_clean foldl_congr_step
#verify_clean denote_seq_congr
#verify_clean denote_embed_congr

end FormalRV.Shor.ProgramAdapters.DenoteCongruence
