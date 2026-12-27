import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.AnfFoldValue

/-!
# ANF table loop of `lookupPP` as a basis-function map

This module describes the middle stage of `lookupPP`, the ANF table loop, as a `BasisFn` map. It defines
the action (`tblBit`, `tblInner`, `tblOuter`, `tblAll`), proves the inner fold (`tbl_inner_fold`) and the
outer fold (`tbl_outer_fold`, with the accumulator `tblAcc`), and identifies the accumulator with bit `j`
of the ANF fold (`tblBit_eq_testBit`, `tblAcc_eq_anfFold_bit`).

## The loop

    for 0 ≤ S < 2^a:
      for 0 ≤ jOut < W:
        if (Tanf[tOff + S] >> jOut) % 2 = 1:
          CX(ppBase+S, posBase + posStride*jOut)

is a doubly nested `forRange` whose body is a compile-time conditional: `Tanf` is an array parameter, so
the guard is decided during elaboration and each trip is either one `CX` or `skip`.

## Why it is tractable

Within one outer trip `S`, the inner loop writes `posBase + posStride*j` (distinct across `j` because
`0 < posStride`) and reads `ppBase + S`, which the block's own `requires` puts strictly above every output
wire (`posBase + posStride*W ≤ addrBase ∧ addrBase + a ≤ ppBase`). So the inner loop never reads what it
has written, and each output cell is computed from the state the trip started in. Across `S` every trip
writes the same output band: the loop accumulates the XOR of the selected table rows.

## Section map

§1 the action, §2 the inner fold, §3 the outer fold, §4 the closed form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.TableLoop

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail (bitN)
open FormalRV.Framework

/-! ## §1.  The action. -/

/-- the compile-time guard: bit `j` of the ANF coefficient for monomial `S`. -/
def tblBit (tanf : Nat → Nat) (tOff S j : Nat) : Bool := bitN (tanf (tOff + S)) j == 1

/-- one inner trip `(S, j)` — the `CX`, or nothing. -/
noncomputable def tblInner (tanf : Nat → Nat) (tOff ppBase posBase posStride S j : Nat)
    (g : BasisFn) : BasisFn :=
  if tblBit tanf tOff S j
  then update g (posBase + posStride * j)
        (xor (g (posBase + posStride * j)) (g (ppBase + S)))
  else g

/-- one outer trip `S` — the whole inner loop. -/
noncomputable def tblOuter (tanf : Nat → Nat) (tOff ppBase posBase posStride W S : Nat)
    (g : BasisFn) : BasisFn :=
  (List.range W).foldl
    (fun g j => tblInner tanf tOff ppBase posBase posStride S j g) g

/-- the whole table loop, `A` outer trips (`A = 2^a` at the call site). -/
noncomputable def tblAll (tanf : Nat → Nat) (tOff ppBase posBase posStride W A : Nat)
    (g : BasisFn) : BasisFn :=
  (List.range A).foldl
    (fun g S => tblOuter tanf tOff ppBase posBase posStride W S g) g

/-! ## §2.  The inner fold — both halves at once, exactly as `PowerProduct.ppInner_fold`. -/

theorem tbl_inner_fold (tanf : Nat → Nat) (tOff ppBase posBase posStride W S : Nat)
    (hstride : 0 < posStride)
    (hsep : posBase + posStride * W ≤ ppBase + S)
    (g : BasisFn) :
    ∀ m : Nat, m ≤ W →
      (∀ w : Nat, (∀ j : Nat, j < m → w ≠ posBase + posStride * j) →
          (List.range m).foldl
            (fun g j => tblInner tanf tOff ppBase posBase posStride S j g) g w = g w)
      ∧ (∀ j : Nat, j < m →
          (List.range m).foldl
            (fun g j => tblInner tanf tOff ppBase posBase posStride S j g) g
            (posBase + posStride * j)
            = xor (g (posBase + posStride * j))
                (tblBit tanf tOff S j && g (ppBase + S))) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨fun w _ => rfl, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
      intro hn
      obtain ⟨ihoff, ihat⟩ := ih (by omega)
      have hstep : (List.range (n + 1)).foldl
            (fun g j => tblInner tanf tOff ppBase posBase posStride S j g) g
          = tblInner tanf tOff ppBase posBase posStride S n
              ((List.range n).foldl
                (fun g j => tblInner tanf tOff ppBase posBase posStride S j g) g) := by
        rw [List.range_succ, List.foldl_append]; rfl
      -- distinct `j` write distinct wires
      have hne : ∀ j : Nat, j < n → posBase + posStride * n ≠ posBase + posStride * j := by
        intro j hj hEq
        have : posStride * j < posStride * n := Nat.mul_lt_mul_of_pos_left hj hstride
        omega
      -- the two wires trip `n` reads, untouched by trips `< n`
      have hT : (List.range n).foldl
            (fun g j => tblInner tanf tOff ppBase posBase posStride S j g) g
            (posBase + posStride * n) = g (posBase + posStride * n) :=
        ihoff _ (fun j hj => hne j hj)
      have hR : (List.range n).foldl
            (fun g j => tblInner tanf tOff ppBase posBase posStride S j g) g (ppBase + S)
            = g (ppBase + S) := by
        refine ihoff _ (fun j hj => ?_)
        have hjW : j < W := by omega
        have h1 : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hjW hstride
        omega
      -- a TARGETED equation, not `unfold`: unfolding `tblInner` rewrites it INSIDE the
      --   `List.foldl` lambda too, and then `hT`/`hR` no longer match.
      have hIf : ∀ (i : Nat) (g' : BasisFn),
          tblInner tanf tOff ppBase posBase posStride S i g'
            = if tblBit tanf tOff S i
              then update g' (posBase + posStride * i)
                    (xor (g' (posBase + posStride * i)) (g' (ppBase + S)))
              else g' := fun _ _ => rfl
      refine ⟨fun w hw => ?_, fun j hj => ?_⟩
      · rw [hstep, hIf n]
        by_cases hb : tblBit tanf tOff S n = true
        · rw [ite_eq_left hb]
          show update _ _ _ w = _
          rw [update, ite_eq_right (hw n (by omega))]
          exact ihoff w (fun j hj => hw j (by omega))
        · rw [ite_eq_right hb]
          exact ihoff w (fun j hj => hw j (by omega))
      · rw [hstep]
        by_cases hjn : j = n
        · subst hjn
          rw [hIf j]
          by_cases hb : tblBit tanf tOff S j = true
          · rw [ite_eq_left hb]
            show update _ _ _ (posBase + posStride * j) = _
            rw [update, ite_eq_left rfl, hT, hR, hb]
            simp
          · have hb' : tblBit tanf tOff S j = false := by simpa using! hb
            rw [ite_eq_right hb, hT, hb']
            simp
        · rw [hIf n]
          by_cases hb : tblBit tanf tOff S n = true
          · rw [ite_eq_left hb]
            show update _ _ _ (posBase + posStride * j) = _
            rw [update, ite_eq_right (fun h => hjn (by
              have hmm : posStride * j = posStride * n := by omega
              exact Nat.eq_of_mul_eq_mul_left hstride hmm))]
            exact ihat j (by omega)
          · rw [ite_eq_right hb]; exact ihat j (by omega)


/-! ## §3.  The outer fold — the loop accumulates.

Across `S` every trip writes the SAME output band, so unlike the inner loop this one genuinely
reads what earlier trips wrote.  What it does NOT disturb is the power-product register: the
`requires` puts the whole output band strictly below `ppBase`, so `g (ppBase + S)` is the same at
every trip — which is what makes the accumulation a clean XOR fold. -/

/-- the XOR of the selected table bits, over the first `A` monomials.  `sel S` is the
power-product register's cell `S`. -/
def tblAcc (tanf : Nat → Nat) (tOff : Nat) (sel : Nat → Bool) (j : Nat) : Nat → Bool
  | 0     => false
  | A + 1 => xor (tblAcc tanf tOff sel j A) (tblBit tanf tOff A j && sel A)

theorem tbl_outer_fold (tanf : Nat → Nat) (tOff ppBase posBase posStride W : Nat)
    (hstride : 0 < posStride)
    (hsep : posBase + posStride * W ≤ ppBase)
    (g : BasisFn) :
    ∀ A : Nat,
      (∀ w : Nat, (∀ j : Nat, j < W → w ≠ posBase + posStride * j) →
          tblAll tanf tOff ppBase posBase posStride W A g w = g w)
      ∧ (∀ j : Nat, j < W →
          tblAll tanf tOff ppBase posBase posStride W A g (posBase + posStride * j)
            = xor (g (posBase + posStride * j))
                (tblAcc tanf tOff (fun S => g (ppBase + S)) j A)) := by
  intro A
  induction A with
  | zero => exact ⟨fun w _ => rfl, fun j _ => by simp [tblAll, tblAcc]⟩
  | succ n ih =>
      obtain ⟨ihoff, ihat⟩ := ih
      have hstep : tblAll tanf tOff ppBase posBase posStride W (n + 1) g
          = tblOuter tanf tOff ppBase posBase posStride W n
              (tblAll tanf tOff ppBase posBase posStride W n g) := by
        show (List.range (n+1)).foldl _ g = _
        rw [List.range_succ, List.foldl_append]; rfl
      set g' : BasisFn := tblAll tanf tOff ppBase posBase posStride W n g with hg'
      obtain ⟨inoff, inat⟩ :=
        tbl_inner_fold tanf tOff ppBase posBase posStride W n hstride (by omega) g' W (le_refl W)
      -- the power-product cell this trip reads is below the whole output band
      have hpp : g' (ppBase + n) = g (ppBase + n) := by
        refine ihoff _ (fun j hj => ?_)
        have h1 : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hj hstride
        omega
      refine ⟨fun w hw => ?_, fun j hj => ?_⟩
      · rw [hstep]
        show tblOuter tanf tOff ppBase posBase posStride W n g' w = _
        rw [show tblOuter tanf tOff ppBase posBase posStride W n g' w
              = (List.range W).foldl
                  (fun g j => tblInner tanf tOff ppBase posBase posStride n j g) g' w from rfl,
          inoff w hw]
        exact ihoff w hw
      · rw [hstep]
        show tblOuter tanf tOff ppBase posBase posStride W n g' (posBase + posStride * j) = _
        rw [show tblOuter tanf tOff ppBase posBase posStride W n g' (posBase + posStride * j)
              = (List.range W).foldl
                  (fun g j => tblInner tanf tOff ppBase posBase posStride n j g) g'
                  (posBase + posStride * j) from rfl,
          inat j hj, ihat j hj, hpp]
        show _ = xor (g (posBase + posStride * j))
          (xor (tblAcc tanf tOff (fun S => g (ppBase + S)) j n)
            (tblBit tanf tOff n j && g (ppBase + n)))
        cases g (posBase + posStride * j) <;>
          cases tblAcc tanf tOff (fun S => g (ppBase + S)) j n <;>
          cases (tblBit tanf tOff n j && g (ppBase + n)) <;> rfl

/-! ## §4.  The closed form — the accumulator is the ANF fold's `j`-th bit.

This is where the circuit meets `AnfFoldValue.anfFoldN`, i.e. where the `ensures`' `lookupVal`
becomes what the loop computes.  `sel` is the power-product register, which
`GidneyEkera2021.SemanticProof.ppFold_bands` gives as the submask indicator. -/

theorem tblBit_eq_testBit (tanf : Nat → Nat) (tOff S j : Nat) :
    tblBit tanf tOff S j = Nat.testBit (tanf (tOff + S)) j := by
  unfold tblBit bitN
  by_cases h : Nat.testBit (tanf (tOff + S)) j <;> simp [h]

/-- **THE LOOP'S ACCUMULATOR IS BIT `j` OF THE ANF FOLD.** -/
theorem tblAcc_eq_anfFold_bit (tanf : Nat → Nat) (a W tOff addr : Nat) (sel : Nat → Bool)
    (hsel : ∀ S, FormalRV.Audit.Gidney2025.SubmaskPP.subProd addr S a
              = if sel S then 1 else 0)
    (j : Nat) (hj : j < W) :
    ∀ A : Nat,
      tblAcc tanf tOff sel j A
        = Nat.testBit (FormalRV.Audit.Gidney2025.AnfFold.anfFoldN tanf a W tOff addr A) j := by
  intro A
  induction A with
  | zero => simp [tblAcc, FormalRV.Audit.Gidney2025.AnfFold.anfFoldN]
  | succ n ih =>
      show xor (tblAcc tanf tOff sel j n) (tblBit tanf tOff n j && sel n) = _
      rw [ih, tblBit_eq_testBit]
      show _ = Nat.testBit
        (FormalRV.QParamSpec.BasisRail.xorNN W
          (FormalRV.Audit.Gidney2025.AnfFold.anfFoldN tanf a W tOff addr n)
          (FormalRV.Audit.Gidney2025.SubmaskPP.subProd addr n a * tanf (tOff + n))) j
      rw [FormalRV.QParamSpec.BasisRail.testBit_xorNN _ _ W j hj]
      -- the monomial's contribution is the table row when the submask fires, else `0`
      have hcontrib : Nat.testBit
          (FormalRV.Audit.Gidney2025.SubmaskPP.subProd addr n a * tanf (tOff + n)) j
          = (Nat.testBit (tanf (tOff + n)) j && sel n) := by
        rw [hsel n]
        cases hs : sel n
        · simp
        · simp
      rw [hcontrib]


/-! ## §5.  Where `lookupPP` stands after this file.

DONE — the whole value side and both unitary stages of the body:
  * `powerProduct` — reused from GE2021's lane (`SemanticProof.ppWhole_basis`, `ppFold_bands`,
    `pp_lower`); the gadget is declared byte-for-byte identically in the two `.prog`s.
  * the `isSubmask` ↔ `ppProd` bridge, arithmetic AND `evalF`
    (`SubmaskIsPowerProduct.isSubmask_is_the_power_product`).
  * `bitXor` / `anfFold` / `lookupVal` as numbers (`AnfFoldValue`).
  * THIS FILE: the ANF table loop as a `BasisFn` map, and its accumulator identified with bit `j`
    of the ANF fold.

REMAINING:
  1. **`powerProductRelease` — the MEASURING half, and the real remaining cost.**  Per cell it is
     `H ; measure ↦ c[…] ; when c[…] : CZ, X`, so the row's output is a MIXTURE, its driver is
     `specTriple_of_basis_mixture`, and its ledger is an `MxLC`.  GE2021 has NO row for it
     either — `GE2021.prog` declares the gadget with no `spec` block — so nothing transports and
     it is new in BOTH lanes.  On the `gLoop2` calibration this is the ~1,400-line "new shape".
  2. the LOWERING of `lookupPP`'s own body (`elab_call_idM` → `elab_forRange_at` twice → the
     `Circ.ite` on a `GPred`), joining the three stages.
  3. assembly through `SpecTriple.seqWriter` — its `hpres` is probed
     (`Audit/CompositionRuleHasTeeth.seqWriter_hpres_has_teeth`) and the `⊗` split is available
     (`satisfiesWriter_tensor`).

AND THE CONSUMPTION CONSTRAINT STANDS: `AnfFoldValue` §3 shows `lookupVal` needs fuel
`F + 2^a*(W+2) + a + 3`, exponential in the window size.  A consumer at a numeral fuel gets the
true value only for very small `a`. -/

#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tbl_inner_fold
#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tbl_outer_fold
#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tblBit_eq_testBit
#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tblAcc_eq_anfFold_bit

end FormalRV.Audit.Gidney2025.TableLoop
