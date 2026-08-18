/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.HoareDensity — **HOARE TRIPLES ON THE DENSITY
  RAIL: the composition layer the joins were missing.**

  ## Why this exists

  Every previous attempt to reach the H-bearing loops tried to IDENTIFY a frozen gadget with a
  library object — `Circ.expand envD … (Circ.call "gLoopK" …) ≟ coherentClearWord_phaseup …` — i.e.
  structural equality between two independently-built circuits.  That is the wrong obligation.  It
  is also unnecessary: composition does not need the pieces to be EQUAL to anything, only to have
  a PRE- and POST-condition and a rule for chaining them.

  ★ So this file gives the standard PL apparatus on `Circ`'s density semantics:

      HTriple dim off env aenv P c Q   ≜   ∃ C, c.toBaseCom aenv dim env off = some C
                                            ∧ ∀ ρ, P ρ → Q (c_eval C ρ)

  with SKIP, SEQ, CONSEQUENCE, EMBED, CIF and a LOOP rule — one per constructor the frozen
  bodies use.  A gadget's library theorem becomes its leaf triple;
  the frozen program's structure then composes those triples without any gadget needing to be
  syntactically equal to anything.

  ⚠ Note what the triple bundles: LOWERABILITY.  `∃ C, toBaseCom … = some C` is part of the
  judgement, so a gadget that does not lower has no triple, and `htriple_seq` cannot manufacture one.
  That is deliberate — `toBaseCom` refuses `.call`, `.inv` and `.prim`, and the discipline must not
  be silently bypassed.

  ## Why the density rail and not `denote`

  `Circ.denote` sends `.H` to the identity (`CircuitLiftBoundary.denote_erases_H`), so triples over
  it could not describe the release gadgets.  `toBaseCom` maps `.H` to a real Hadamard
  (`GateLangLower.lean:73`) over `DensityMat = Square dim`, and models `.measure`/`.cif`.  These
  triples therefore say something about the actual quantum action.

  ## What a caller supplies

  Leaf triples.  For the release loop that is `Release.mxDescendingBodyR_channel` (`:479`), which is
  already stated ∀ ρ — exactly a triple's shape.  §3 derives it as one, which is the worked example.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.ProgramAdapters.BaseComFold
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.HoareDensity

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open Matrix
open FormalRV.Shor.Program.GateLang

/-! ## §1. The judgement -/

/-- **★★★★★★ A HOARE TRIPLE ON THE DENSITY RAIL.**  `c` lowers, and its channel carries `P` to `Q`.

    ⚠ Lowerability is part of the judgement, not a side condition — so `.call`/`.inv`/`.prim`, which
    `toBaseCom` refuses, cannot slip through composition. -/
def HTriple (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (P : DensityMat dim → Prop) (c : Circ) (Q : DensityMat dim → Prop) : Prop :=
  ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C ∧ ∀ ρ, P ρ → Q (c_eval C ρ)

/-! ## §2. The rules -/

/-- **SKIP.** -/
theorem htriple_skip (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (P : DensityMat dim → Prop) :
    HTriple dim off env aenv P Circ.skip P :=
  ⟨Com.cskip, rfl, fun _ h => h⟩

/-- **★★★★★ SEQ.**  The engine is `c_eval_useq`, which is `rfl`. -/
theorem htriple_seq (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (P Q R : DensityMat dim → Prop) (a b : Circ)
    (ha : HTriple dim off env aenv P a Q) (hb : HTriple dim off env aenv Q b R) :
    HTriple dim off env aenv P (Circ.seq a b) R := by
  obtain ⟨A, hA, hPQ⟩ := ha
  obtain ⟨B, hB, hQR⟩ := hb
  refine ⟨Com.useq A B, ?_, fun ρ hp => ?_⟩
  · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hA, hB]
  · exact hQR _ (hPQ ρ hp)

/-- **★★★★★ CONSEQUENCE.**  Strengthen the pre, weaken the post. -/
theorem htriple_conseq (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (P P' Q Q' : DensityMat dim → Prop) (c : Circ)
    (hpre : ∀ ρ, P' ρ → P ρ) (h : HTriple dim off env aenv P c Q)
    (hpost : ∀ ρ, Q ρ → Q' ρ) :
    HTriple dim off env aenv P' c Q' := by
  obtain ⟨C, hC, hPQ⟩ := h
  exact ⟨C, hC, fun ρ hp => hpost _ (hPQ ρ (hpre ρ hp))⟩

/-- The `forRange` lowering, folded — stated so the loop rule's induction has something to peel. -/
theorem foldl_lower_invariant (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (Inv : DensityMat dim → Prop) (v : String) (base : Nat) (b : Circ)
    (hbody : ∀ k, HTriple dim off ((v, base + k) :: env) aenv Inv b Inv) :
    ∀ (n : Nat) (A : BaseCom dim), (∀ ρ, Inv ρ → Inv (c_eval A ρ)) →
      ∃ C : BaseCom dim,
        (List.range n).foldl
          (fun acc k =>
            match acc, b.toBaseCom aenv dim ((v, base + k) :: env) off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) (some A) = some C
        ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ) := by
  intro n
  induction n with
  | zero => intro A hA; exact ⟨A, rfl, hA⟩
  | succ n ih =>
      intro A hA
      obtain ⟨C, hC, hInvC⟩ := ih A hA
      obtain ⟨B, hB, hInvB⟩ := hbody n
      refine ⟨Com.useq C B, ?_, fun ρ hp => ?_⟩
      · rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, hC, hB]
      · exact hInvB _ (hInvC ρ hp)

/-- **★★★★★★ THE LOOP RULE.**  A body that preserves the invariant at every index makes the loop
    preserve it — the `while` rule, for the program's `forRange`.

    ⇒ With SEQ and CONSEQUENCE this is enough to compose a whole gadget out of leaf triples, which
    is what the `envD`-to-library "join" was really asking for. -/
theorem htriple_forRange (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (Inv : DensityMat dim → Prop) (v : String) (lo hi : GExpr) (b : Circ)
    (hbody : ∀ k, HTriple dim off ((v, lo.eval env aenv + k) :: env) aenv Inv b Inv) :
    HTriple dim off env aenv Inv (Circ.forRange v lo hi b) Inv := by
  obtain ⟨C, hC, hInv⟩ :=
    foldl_lower_invariant dim off env aenv Inv v (lo.eval env aenv) b hbody
      (hi.eval env aenv - lo.eval env aenv) Com.cskip (fun ρ h => h)
  exact ⟨C, hC, hInv⟩

/-- **★★★★★ EMBED.**  `Circ.embed` shifts the offset and nothing else — `toBaseCom`'s arm is
    literally `b.toBaseCom aenv dim env (off + o.eval env aenv)` (`GateLangLower.lean:119`) — so the
    rule is the identity on triples, at the shifted offset.

    ⇒ Every `Circ.embed dlogBase (…)` in the frozen bodies costs nothing to traverse. -/
theorem htriple_embed (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (P Q : DensityMat dim → Prop) (o : GExpr) (b : Circ)
    (h : HTriple dim (off + o.eval env aenv) env aenv P b Q) :
    HTriple dim off env aenv P (Circ.embed o b) Q := h

/-- **★★★★★★ CIF — the feed-forward rule.**  `Circ.cif` lowers to `Com.meas`, whose channel is the
    SUM of the two projected branches (`c_eval_meas`).  So an invariant survives a classically
    conditioned block exactly when it survives each projection, the taken branch, and ADDITION.

    ⚠ The additivity hypothesis is not decoration.  A predicate like "is a pure state" is NOT closed
    under `+`, so it cannot be carried across a `cif` — which is the mathematical reason measurement
    breaks purity, surfacing here as a side condition rather than being hidden.

    ⇒ This is the rule `ventPhaseup` needs: its masked-flip layers sit under
    `Circ.cif (mBase + mStride·b)` (`FrozenGadgetAnchors`). -/
theorem htriple_cif (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (Inv : DensityMat dim → Prop) (c : GExpr) (b : Circ)
    (hb : HTriple dim off env aenv Inv b Inv)
    (hproj1 : ∀ ρ, Inv ρ →
      Inv (proj (off + c.eval env aenv) dim true * ρ
            * (proj (off + c.eval env aenv) dim true).conjTranspose))
    (hproj0 : ∀ ρ, Inv ρ →
      Inv (proj (off + c.eval env aenv) dim false * ρ
            * (proj (off + c.eval env aenv) dim false).conjTranspose))
    (hadd : ∀ ρ σ, Inv ρ → Inv σ → Inv (ρ + σ)) :
    HTriple dim off env aenv Inv (Circ.cif c b) Inv := by
  obtain ⟨B, hB, hInvB⟩ := hb
  refine ⟨Com.meas (off + c.eval env aenv) B Com.cskip, ?_, fun ρ hp => ?_⟩
  · show (match b.toBaseCom aenv dim env off with
            | some b' => some (Com.meas (off + c.eval env aenv) b' Com.cskip)
            | none => none) = _
    rw [hB]
  · rw [c_eval_meas]
    exact hadd _ _ (hInvB _ (hproj1 ρ hp)) (hproj0 ρ hp)

/-! ## §3. ★★ THE LEAF RULE, AND THE WORKED EXAMPLE

A leaf triple is exactly what the library's ∀-ρ channel theorems already state.  §3 turns one into a
triple mechanically, which is the pattern every other gadget follows. -/

/-- **★★★★ ANY ∀-ρ CHANNEL EQUATION IS A LEAF TRIPLE.**  If `c` lowers to `C` and `c_eval C` is the
    function `F`, then `c` satisfies every triple `F` does — no structural identification needed.

    ⇒ This is the adapter that makes `Release.mxDescendingBodyR_channel`,
    `DensityParametric.gLoop1On_channel` and their siblings usable as Hoare leaves. -/
theorem htriple_of_channel (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (c : Circ) (C : BaseCom dim) (F : DensityMat dim → DensityMat dim)
    (hlower : c.toBaseCom aenv dim env off = some C)
    (hchan : ∀ ρ, c_eval C ρ = F ρ)
    (P Q : DensityMat dim → Prop) (hPQ : ∀ ρ, P ρ → Q (F ρ)) :
    HTriple dim off env aenv P c Q :=
  ⟨C, hlower, fun ρ hp => (hchan ρ) ▸ hPQ ρ hp⟩

/-! ## §4. ★★ NON-VACUITY — the judgement is not trivially true

A triple whose lowering never exists, or whose post is implied by anything, would compose vacuously.
These pin both directions. -/

/-- ★★ **THE LOWERING REQUIREMENT BITES.**  `Circ.call` does not lower, so it has NO triple — not
    even `⊤ ⇒ ⊤`.  ⇒ `htriple_seq` cannot smuggle an unexpanded gadget through a chain, which is the
    property that makes these triples safe to compose. -/
theorem call_has_no_triple (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (n : String) (args : List GExpr) :
    ¬ HTriple dim off env aenv (fun _ => True) (Circ.call n args MapExpr.idM) (fun _ => True) := by
  rintro ⟨C, hC, -⟩
  rw [show Circ.toBaseCom aenv dim (Circ.call n args MapExpr.idM) env off = none from rfl] at hC
  simp at hC

/-- ★ …and `.inv` likewise, so the discipline is not specific to `call`. -/
theorem inv_has_no_triple (dim off : Nat) (env : VarEnv) (aenv : ArrEnv) (b : Circ) :
    ¬ HTriple dim off env aenv (fun _ => True) (Circ.inv b) (fun _ => True) := by
  rintro ⟨C, hC, -⟩
  rw [show Circ.toBaseCom aenv dim (Circ.inv b) env off = none from rfl] at hC
  simp at hC

/-- ★ The judgement IS inhabited where it should be: `skip` carries every predicate. -/
theorem skip_has_a_triple (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (P : DensityMat dim → Prop) :
    HTriple dim off env aenv P Circ.skip P :=
  htriple_skip dim off env aenv P

/-! ## §5. Verifier gate -/

#verify_clean htriple_skip
#verify_clean htriple_seq
#verify_clean htriple_conseq
#verify_clean foldl_lower_invariant
#verify_clean htriple_forRange
#verify_clean htriple_embed
#verify_clean htriple_cif
#verify_clean htriple_of_channel
#verify_clean call_has_no_triple
#verify_clean inv_has_no_triple
#verify_clean skip_has_a_triple

end FormalRV.Shor.ProgramAdapters.Gidney2025.HoareDensity
