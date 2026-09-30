/-
  FormalRV.Shor.ProgramAdapters.EraseH
  ─────────────────────────────────────
  THE X-BASIS FRAGMENT REPAIR: `H` is the identity on bit values, so a gadget that measures in the
  X BASIS may be welded through the `Circ` → `EGate` rail after all.

  ## The problem this closes

  `CircEGateBridge.mzFragment = basisDefined && mzOnly && ctrlFree`, and `Circ.basisDefined`
  REJECTS `H`.  But an X-basis measurement IS `H ; mz` (`main.tex:1289-1291` for Gidney 2025;
  `ge2021Unlookup` for GE2021), so every paper-faithful measured uncompute in this repo is OUTSIDE
  the fragment its own weld rail requires.  Measured: `mzFragment` of the Gidney 2025 keystone as
  the program now emits it is `false`, purely because of the `H`s.

  ## Why the exclusion is CONSERVATIVE rather than essential

  Both sides of the bridge already agree on `H`:

    `Circ.denote env aenv (.H _) s = s`            (GateLang: "not diagonal; no bit-value meaning")
    `toEGate env aenv (.H _)     = .base .I`,  and `EGate.applyNat (.base .I) f = f`

  `basisDefined` excludes `H` because `H` has no bit-value MEANING — the right guard for the
  question "does this program have a basis-state semantics at all", and the wrong one for "do these
  two bit-value denotations agree".  Note the contrast with `call`/`inv`/`prim`, which
  `basisDefined` also rejects and which must STAY rejected: there the identity reading is
  DEGENERATE (an un-inlined call means nothing), whereas for `H` it is CORRECT.

  ★ This is the same fact that made the G1 measurement-basis defect invisible to every `runOn`
  guard for months.  Here it is load-bearing in the useful direction: precisely because `H` cannot
  change a bit value, erasing it cannot change the bit-value denotation.

  ## The route taken, and why

  `eraseH` + `denote_eraseH`, rather than re-proving the bridge under a weaker fragment predicate.
  It touches NO shared module (the bridge and its fragment guard are unchanged), it is a single
  induction whose `H` case is `rfl`, and it composes with every existing rail theorem by rewriting.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.EraseH

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-- **Erase every `H`**, replacing it by `skip`.  Structural everywhere else. -/
def eraseH : Circ → Circ
  | .H _                 => .skip
  | .seq a b             => .seq (eraseH a) (eraseH b)
  | .cif c b             => .cif c (eraseH b)
  | .cifPar v n c q b    => .cifPar v n c q (eraseH b)
  | .ctrl q b            => .ctrl q (eraseH b)
  | .embed o b           => .embed o (eraseH b)
  | .ite p a b           => .ite p (eraseH a) (eraseH b)
  | .forRange v lo hi b  => .forRange v lo hi (eraseH b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (eraseH b)
  | .forRangeDown v hi b => .forRangeDown v hi (eraseH b)
  | c                    => c

/-- Fold congruence: pointwise-equal step functions give equal folds.  Mathlib has no
`List.foldl_congr` in this form, so it is proved here (two lines) rather than worked around. -/
private theorem foldl_congr' {α β : Type} (f g : α → β → α) (l : List β) (a : α)
    (h : ∀ acc b, f acc b = g acc b) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, h, ih]

/-- **THE LEMMA** — erasing `H` does not change the bit-value denotation.

The `H` case is `rfl` on both sides: `denote (.H _) s = s` and `denote .skip s = s`.  Every other
case is a congruence, and the three loop forms are `List.foldl` congruences over the same range. -/
theorem denote_eraseH :
    ∀ (c : Circ) (env : VarEnv) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)),
      Circ.denote env aenv (eraseH c) s = Circ.denote env aenv c s := by
  intro c
  induction c with
  | skip => intro env aenv s; rfl
  | X q => intro env aenv s; rfl
  | CX a b => intro env aenv s; rfl
  | CCX a b c => intro env aenv s; rfl
  | H q => intro env aenv s; rfl
  | Rz q k => intro env aenv s; rfl
  | measure q c => intro env aenv s; rfl
  | prim n args => intro env aenv s; rfl
  | call n args => intro env aenv s; rfl
  | cif c b ih => intro env aenv s; simp only [eraseH, Circ.denote]; split <;> simp [ih]
  | cifPar v n c q b ih => intro env aenv s; simp only [eraseH, Circ.denote, ih]
  | ctrl q b ih => intro env aenv s; simp only [eraseH, Circ.denote]; split <;> simp [ih]
  | embed o b ih => intro env aenv s; simp only [eraseH, Circ.denote, ih]
  | ite p a b iha ihb =>
      intro env aenv s; simp only [eraseH, Circ.denote]; split <;> simp [iha, ihb]
  | seq a b iha ihb => intro env aenv s; simp only [eraseH, Circ.denote, iha, ihb]
  | forRange v lo hi b ih =>
      intro env aenv s
      simp only [eraseH, Circ.denote]
      exact foldl_congr' _ _ _ _ (fun acc k => ih ((v, lo.eval env aenv + k) :: env) aenv acc)
  | forRangeH v lo hi b ih =>
      intro env aenv s
      simp only [eraseH, Circ.denote]
      exact foldl_congr' _ _ _ _ (fun acc k => ih ((v, lo.eval env aenv + k) :: env) aenv acc)
  | forRangeDown v hi b ih =>
      intro env aenv s
      simp only [eraseH, Circ.denote]
      exact foldl_congr' _ _ _ _ (fun acc k => ih ((v, k) :: env) aenv acc)

end FormalRV.Shor.ProgramAdapters.EraseH

#verify_clean FormalRV.Shor.ProgramAdapters.EraseH.denote_eraseH
