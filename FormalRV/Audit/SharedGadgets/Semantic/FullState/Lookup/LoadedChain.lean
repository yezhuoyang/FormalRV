import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame

/-!
# The five rows of `gLaRwAtLoaded` in sequence

This module composes the five rows of the loaded lookup-add `gLaRwAtLoaded`: copy, copy, lookup-add,
uncopy, uncopy, each read from its own action on inputs precomposed with a word map `v`. `lw_chainV`
reads the lookup-add through any row `inp3 ↦ g3` that fixes the word after the two copies and writes the
word `lwX3` reads.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gLaRwAtLoaded`: the five rows in sequence

`lw_chainV` reads the lookup-add through any row `inp3 ↦ g3` that fixes the word after the two
copies and writes the word `lwX3` reads, on inputs precomposed with `v`. `lw_chain` is its
instance at GE2021's own lookup-add row. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof (copyWindowN)
open GEWordContract
open Matrix

section LWChain

variable {dim W g L P tg ob zb ctrl cb eb ew sb k wE wM tOff : Nat} {T : Nat → Nat}

/-- copy, copy, lookup-add, uncopy, uncopy: each row read from its own action, on inputs
precomposed with `v` -/
theorem lw_chainV (G : LWLay dim W g L P tg ob zb ctrl cb eb ew sb k wE wM)
    (C1 C2 C3 C4 C5 : BaseCom dim)
    (h1 : PairAction C1 id (fun z ↦ word dim (copyWindowN z wE eb ew zb wE)))
    (h2 : PairAction C2 id (fun z ↦ word dim (copyWindowN z wM sb k (zb + wE) wM)))
    (inp3 g3 : Nat → Nat)
    (h3 : MargAction C3 inp3 (restWires dim (gapWires dim cb (cb + laM (wE + wM) W))) g3)
    (h4 : PairAction C4 id (fun z ↦ word dim (copyWindowN z wM sb k (zb + wE) wM)))
    (h5 : PairAction C5 id (fun z ↦ word dim (copyWindowN z wE eb ew zb wE)))
    (v : Nat → Nat) (hv : ∀ z, z < 2 ^ dim → v z < 2 ^ dim)
    (hfix3 : ∀ z, inp3 (lwX2 P L ob zb ctrl cb eb ew sb k wE wM W (v z)) =
      lwX2 P L ob zb ctrl cb eb ew sb k wE wM W (v z))
    (hout3 : ∀ z, g3 (lwX2 P L ob zb ctrl cb eb ew sb k wE wM W (v z)) =
      lwX3 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T (v z))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + laM (wE + wM) W)))
      (c_eval (Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 C5))))
        (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) (v z)) α *
          (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) (v z))
            α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (lwQN P L g tg ob zb (lwS wE wM) ctrl eb ew sb k wE wM tOff T
          (v z)) cb (cb + laM (wE + wM) W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (lwQN P L g tg ob zb (lwS wE wM) ctrl eb ew sb k wE wM tOff
          T (v z)) cb (cb + laM (wE + wM) W - cb) 0) α)ᴴ := by
  have ⟨hwE, hwM, G0, hze, hec, hsz, hst, hso⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  have hR : ∀ q ∈ restWires dim (gapWires dim cb (cb + laM (wE + wM) W)),
      cb ≤ q ∧ q < cb + laM (wE + wM) W := fun q hq ↦ (mem_gapRest (by omega) q).mp hq
  have fC2 := bandFrame_cw wM sb k (zb + wE) cb (cb + laM (wE + wM) W) (Or.inl (by omega))
    (Or.inl (by omega))
  have fC1 := bandFrame_cw wE eb ew zb cb (cb + laM (wE + wM) W) (Or.inl (by omega))
    (Or.inl (by omega))
  have hρ0 := wordKet_posSemidef dim
    (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) (v z)) α
  have s1 : c_eval C1 (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb
      (laM (wE + wM) W) (v z)) α * (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb
        (laM (wE + wM) W) (v z)) α)ᴴ) =
      wordKet dim (fun z ↦ lwX1 P L ob zb ctrl cb eb ew wE wM W (v z)) α *
        (wordKet dim (fun z ↦ lwX1 P L ob zb ctrl cb eb ew wE wM W (v z)) α)ᴴ := by
    have h := (MargAction.of_pair h1).on_wordKet (by simp)
      (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) (v z)) α
      (fun z hz ↦ ⟨(lw_lt G (hv z hz)).1, rfl⟩) (fun _ _ w' hw' ↦ by simp at hw')
    rw [forgetRest_nil] at h
    exact h
  have s2 : c_eval C2 (c_eval C1 (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb
      (laM (wE + wM) W) (v z)) α * (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb
        (laM (wE + wM) W) (v z)) α)ᴴ)) =
      wordKet dim (fun z ↦ lwX2 P L ob zb ctrl cb eb ew sb k wE wM W (v z)) α *
        (wordKet dim (fun z ↦ lwX2 P L ob zb ctrl cb eb ew sb k wE wM W (v z)) α)ᴴ := by
    rw [s1]
    have h := (MargAction.of_pair h2).on_wordKet (by simp)
      (fun z ↦ lwX1 P L ob zb ctrl cb eb ew wE wM W (v z)) α
      (fun z hz ↦ ⟨(lw_lt G (hv z hz)).2.1, rfl⟩) (fun _ _ w' hw' ↦ by simp at hw')
    rw [forgetRest_nil] at h
    exact h
  have s3 := h3.on_wordKet (gapRest_lt (by omega))
    (fun z ↦ lwX2 P L ob zb ctrl cb eb ew sb k wE wM W (v z))
    α (fun z hz ↦ ⟨(lw_lt G (hv z hz)).2.2, hfix3 z⟩) (fun z _ w' hw' ↦ by
      have := hR w' hw'
      rw [hout3 z]
      simp (disch := omega) only [lwX3, testBit_setRegN_in, Nat.zero_testBit])
  rw [← s2, show (fun z ↦ g3 (lwX2 P L ob zb ctrl cb eb ew sb k wE wM W (v z))) =
    (fun z ↦ lwX3 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T (v z)) from funext hout3] at s3
  have hρ3 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C3 _ (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C2 _ (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C1 _ hρ0))
  have s4 := (MargAction.of_pair h4).afterS (fun _ ↦ True) (by simp) (gapRest_lt (by omega))
    (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
    (fun x _ _ q hq ↦ fC2.1 x q (hR q hq).1 (hR q hq).2)
    (fun x _ _ ↦ fC2.clr _ hR x) (fun _ _ _ q hq ↦ by simp at hq) _ hρ3 α
    (fun z ↦ lwX3 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T (v z))
    (fun z hz ↦ ⟨(lw_lt34 G (hv z hz)).1, trivial⟩) s3
  rw [List.nil_append] at s4
  have hρ4 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C4 _ hρ3
  have s5 := (MargAction.of_pair h5).afterS (fun _ ↦ True) (by simp) (gapRest_lt (by omega))
    (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
    (fun x _ _ q hq ↦ fC1.1 x q (hR q hq).1 (hR q hq).2)
    (fun x _ _ ↦ fC1.clr _ hR x) (fun _ _ _ q hq ↦ by simp at hq) _ hρ4 α
    (fun z ↦ lwX4 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T (v z))
    (fun z hz ↦ ⟨(lw_lt34 G (hv z hz)).2, trivial⟩) s4
  rw [List.nil_append] at s5
  have hfun : (fun z ↦ copyWindowN (lwX4 P L g tg ob zb ctrl cb eb ew sb k wE wM W tOff T (v z)) wE
      eb ew zb wE) = (fun z ↦ setRegN (lwQN P L g tg ob zb (lwS wE wM) ctrl eb ew sb k wE wM tOff T
        (v z)) cb (cb + laM (wE + wM) W - cb) 0) :=
    funext (fun z ↦ lw_final G (v z))
  rw [c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, s5, hfun]

#verify_clean lw_chainV

end LWChain

end GEFullStatePilot
