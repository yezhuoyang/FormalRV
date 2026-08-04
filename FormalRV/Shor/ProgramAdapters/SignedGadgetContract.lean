import FormalRV.Shor.ProgramAdapters.SignedGadgetCensus

/-!
# ★★★★★★ THE PER-GADGET SIGNED CONTRACT — one shape, and it composes

Up to here each result on the signed rail had its own shape: `SignedBasisAction` about a `BaseUCom`,
`LowersToUnitary` about a `Circ`, `SignedBy` about an `SMap`.  Closing gadgets one at a time needs
ONE record that says everything about one gadget and that composes along the program's own
constructors.  That record is `SignedGadget`.

    SignedGadget dim aenv env off c m
      ↔  ∃ u, LowersToUnitary aenv dim c env off u ∧ SignedBy u m

i.e. **`c` lowers to a measurement-free `BaseCom` whose composite unitary acts on basis vectors with
permutation `m.pm` and sign `m.sg`.**  Against `PreparesMaskedState`'s two obligations:

* `hval`   is `m.pm = the gadget's spec`;
* `hclean` is `m.sg ≡ false` on the support.

So a gadget is "closed" exactly when its `SignedGadget` instance is proved with an `m` whose `pm` is
a spec and whose `sg` is `fun _ => false`.

## What composes

`seq` (§2), `embed` (§2), and the three loop forms via `SignedLoop`'s fold rule.  Those are the
constructors the frozen gadgets are built from, so a contract for a gadget follows from contracts
for its parts — which is the point of having a record at all.

## ⚠ Scope

Measurement-free by construction: `comUnitary` refuses `Com.meas`, so `SignedGadget` is UNAVAILABLE
for the 33 gadgets whose bodies contain a release, and the census
(`SignedGadgetCensus`) says exactly which those are.  That is a boundary, not an omission — the
measured gadgets are the business of `SignedRelease` / `SignedReleaseKraus`, whose statements are
per-outcome-branch and therefore cannot be `SignedGadget`s.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open Matrix

set_option autoImplicit false

/-! ## §1. THE RECORD -/

/-- **A gadget's signed contract**: `c` lowers to a measurement-free `BaseCom` whose composite
unitary has permutation `m.pm` and sign `m.sg`. -/
def SignedGadget (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : Circ) (m : SMap) : Prop :=
  ∃ u : BaseUCom dim, LowersToUnitary aenv dim c env off u ∧ SignedBy u m

/-- Unpacking `LowersToUnitary`: the lowering exists and the extractor succeeds on it. -/
theorem lowersToUnitary_split {dim : Nat} {aenv : ArrEnv} {c : Circ} {env : VarEnv} {off : Nat}
    {u : BaseUCom dim} (h : LowersToUnitary aenv dim c env off u) :
    ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C ∧ comUnitary C = some u := by
  unfold LowersToUnitary at h
  cases hC : c.toBaseCom aenv dim env off with
  | none => rw [hC] at h; simp at h
  | some C => exact ⟨C, rfl, by rw [hC] at h; exact h⟩

/-- A gadget contract IS a statement about the gadget's channel. -/
theorem signedGadget_channel {dim : Nat} (hd : 0 < dim) {aenv : ArrEnv} {c : Circ} {env : VarEnv}
    {off : Nat} {m : SMap} (h : SignedGadget dim aenv env off c m) :
    ∃ (C : BaseCom dim) (u : BaseUCom dim), c.toBaseCom aenv dim env off = some C
      ∧ (∀ ρ : DensityMat dim, c_eval C ρ = uc_eval u * ρ * (uc_eval u)ᴴ)
      ∧ (∀ f : Nat → Bool, uc_eval u * f_to_vec dim f = sgn (m.sg f) • f_to_vec dim (m.pm f)) := by
  obtain ⟨u, hlow, hsig⟩ := h
  obtain ⟨C, hC, hu⟩ := lowersToUnitary_split hlow
  exact ⟨C, u, hC, c_eval_of_comUnitary hd C u hu, hsig⟩

/-! ## §2. COMPOSITION ALONG THE PROGRAM'S OWN CONSTRUCTORS -/

/-- `seq` — reusing `CircBaseComBridge.toBaseCom_seq` for the lowering half. -/
theorem signedGadget_seq {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat}
    {c₁ c₂ : Circ} {m₁ m₂ : SMap}
    (h₁ : SignedGadget dim aenv env off c₁ m₁) (h₂ : SignedGadget dim aenv env off c₂ m₂) :
    SignedGadget dim aenv env off (Circ.seq c₁ c₂) (m₁.comp m₂) := by
  obtain ⟨u₁, hl₁, hs₁⟩ := h₁
  obtain ⟨u₂, hl₂, hs₂⟩ := h₂
  obtain ⟨C₁, hC₁, hu₁⟩ := lowersToUnitary_split hl₁
  obtain ⟨C₂, hC₂, hu₂⟩ := lowersToUnitary_split hl₂
  refine ⟨UCom.seq u₁ u₂, ?_, signedBy_seq hs₁ hs₂⟩
  unfold LowersToUnitary
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off c₁ c₂
        C₁ C₂ hC₁ hC₂]
  simp only [Option.bind_some, comUnitary, hu₁, hu₂]

/-- `embed` — the lowering just shifts the offset (`GateLangLower.lean:120`), and the signed action
is unchanged, so a contract at `off + o` is a contract for the embed at `off`. -/
theorem signedGadget_embed {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat}
    {o : GExpr} {b : Circ} {m : SMap}
    (h : SignedGadget dim aenv env (off + o.eval env aenv) b m) :
    SignedGadget dim aenv env off (Circ.embed o b) m := h

/-! ## §3. ★★★★★ CLOSING A GADGET: the straight-line harvest, in contract form

For any straight-line gadget body, `SignedGadgetCensus.straightLine_signed` supplies the signed
action with `sg = fun _ => false` and `pm = Gate.applyNat`.  What is still needed to make it a
`SignedGadget` is that the lowering agrees with `Gate.toUCom` as a TERM, which is why this section
takes the lowering as a hypothesis rather than manufacturing it. -/

/-- **★★★★★ A STRAIGHT-LINE GADGET'S CONTRACT.**

`hclean` is discharged inside the record: the sign is `fun _ => false` by construction, so any
`PhaseCleanOn` obligation for this gadget is immediate.  What remains is `hval` alone, and it is a
`Gate.applyNat` statement. -/
theorem signedGadget_of_straightLine {dim : Nat} (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat) (g : Gate)
    (hg : c.toGate? env aenv = some g) (hwt : Gate.WellTyped dim (gateShift off g))
    (hlow : LowersToUnitary aenv dim c env off (Gate.toUCom dim (gateShift off g))) :
    SignedGadget dim aenv env off c ⟨fun _ => false, Gate.applyNat (gateShift off g)⟩ :=
  ⟨Gate.toUCom dim (gateShift off g), hlow, signed_of_gate dim (gateShift off g) hwt⟩

/-- The `hclean` half, extracted: a straight-line gadget is phase-clean on EVERY support. -/
theorem straightLine_gadget_phaseClean {ι : Type} (S : Finset ι) (x : ι → (Nat → Bool))
    (g : Gate) (off : Nat) :
    PhaseCleanOn (SMap.sg ⟨fun _ => false, Gate.applyNat (gateShift off g)⟩) S x :=
  fun _ _ => rfl

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: the record is inhabited at a non-degenerate gadget — a single `CX`, which really
does move a bit. -/
theorem signedGadget_witness (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : GExpr)
    (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (hab : off + a.eval env aenv ≠ off + b.eval env aenv) :
    SignedGadget dim aenv env off (Circ.CX a b)
      ⟨fun _ => false,
        fun f => update f (off + b.eval env aenv)
          (xor (f (off + b.eval env aenv)) (f (off + a.eval env aenv)))⟩ :=
  ⟨BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv), rfl,
    signed_CNOT dim (off + a.eval env aenv) (off + b.eval env aenv) ha hb hab⟩

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL — the record REFUSES a measured gadget.**

`Circ.mz` lowers to a `Com.meas`, and `comUnitary` is `none` there, so `LowersToUnitary` — hence
`SignedGadget` — is unsatisfiable for it at every `u`.  This is why the 33 measured gadgets are
outside this record by construction rather than by omission. -/
theorem signedGadget_refuses_mz (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q : GExpr) (u : BaseUCom dim) :
    ¬ LowersToUnitary aenv dim (Circ.mz q) env off u := by
  intro h
  obtain ⟨C, hC, hu⟩ := lowersToUnitary_split h
  rw [show (Circ.mz q).toBaseCom aenv dim env off
        = some (Com.useq (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
            (Com.meas (off + q.eval env aenv)
              (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)) from rfl] at hC
  cases hC
  simp [comUnitary] at hu

#verify_clean lowersToUnitary_split
#verify_clean signedGadget_channel
#verify_clean signedGadget_seq
#verify_clean signedGadget_embed
#verify_clean signedGadget_of_straightLine
#verify_clean straightLine_gadget_phaseClean
#verify_clean signedGadget_witness
#verify_clean signedGadget_refuses_mz

end FormalRV.Shor.ProgramAdapters.SignedBasis
