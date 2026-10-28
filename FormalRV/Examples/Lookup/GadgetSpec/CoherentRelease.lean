import FormalRV.Examples.Lookup.GadgetSpec.ReleaseControl

/-!
# Lookup spec: the X-basis release at the demo point

This part proves the parts of the coherent-load argument that hold of the shipped program at the
demo point. `demoCom_is_the_lowering` and `demo_release_is_measStep` pin the lowering and its release
by `rfl`, `demoRelease_records_into_a_private_slot` and `LookupW_constrains_the_record_band` place the
record slot above the qubit footprint, `demoPrefix_transports_the_superposition` carries the address
superposition through the reversible prefix, and `demoLab5_is_the_AND` and
`demoLab5_released_is_the_load` show the released label is the ideal load. `lookup_S_stands_open`
records what remains of `S`.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Lookup.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open Matrix

/-! ### §10a-ter. The X-basis release under the record-index lowering

This section proves the parts of the coherent-load argument that hold of the shipped program at
the demo point; `lookupS` itself does not hold there (§10a-ter-bis).

**The release leaves a receipt, so `lookupS`'s rank-one equation is unsatisfiable.**
`Circ.toBaseCom` honours `Circ.measure`'s record index, so the release is

    H q ⨾ meas q (X s) cskip ⨾ meas s (P ⨾ X q) cskip

— `MeasuredLookupUncompute.measBitUncompute` plus a recorded outcome on wire `s`, which differs
from `MeasuredANDUncompute.measANDUncompute` in a way no `c_equiv` can absorb: wire `s` is set
when the outcome is 1.  `Circ`'s record slots and its qubit wires are one index space, so the
receipt is a wire of the same register, and the output of the release is a rank-two cq state: two
half-weight branches carrying the same data label and differing exactly on `s`.  `RecordedRelease`
says this in its own words (§5, on `mxAtCell`): *"`c_eval` of a `Com.meas` returns the SUM of the
two branches, so the output of §4 is a rank-2 cq state.  A postcondition of the form
`BranchOnRecord …` is therefore FALSE for every `A`, `B` … The record-branch content is recovered
by CONDITIONING on the record wire"*.  `lookupS` (§4) asks for `c_eval C ρ_in = pureVec (outVec …)`,
a rank-one density in which the record wire reads `f`'s value, so no recording release satisfies
it, at any layout.  The record-sliced reading that can be satisfied is `lookupS_recorded` (§4-bis).

**The record slot is private.**  The record base is the program's own qubit width
`ctrl + 1 = 4`; the recording `X` targets wire `4` and the guard measures wire `4`, both above the
qubit footprint `[0,3]`; `LookupW.hdim` demands `ctrl + 2^d ≤ dim` and `cleanInput` puts the band
in `|0⟩`.  `demoRelease_records_into_a_private_slot` states this shape on the elaborate by `rfl`,
and `LookupW_constrains_the_record_band` states the clause.  `lookupS_recorded` is not refuted at
the demo point by the layout; it is unproved.

## What is proved

1. `demoCom_is_the_lowering` (`rfl`) — the canonical path's own output.  Its last three nodes are
   `H 1`, `meas 1 (X 4) cskip` (the recording measurement) and
   `meas 4 (H 0 ; CNOT 3 0 ; H 0 ; X 1) cskip` (the guard, on the record slot).
2. `demo_release_is_measStep` (`rfl`) — that release is
   `MeasuredRelease.measStep (lit 1) (lit 4) (czBody (lit 3) (lit 0))`, the term the adapter
   column reasons about, record slot included.  This is the anti-lookalike anchor: `⨾` is
   `infixr`, so the parenthesisation is load-bearing and `rfl` pins it, and it pins the slot.
   `czBody`'s `lit 0` is `addrBase`.
3. `demoPrefix_transports_the_superposition` — the reversible prefix (`X 3`, `CCX 3 0 1`, the two
   leaves, the two `CNOT 3 1`) carries `Σ_k α_k |g_k⟩` to `Σ_k α_k |π g_k⟩` with no phase at all:
   each factor is `Com.embedU` of a permutation, so `f_to_vec_X_uc_eval` / `f_to_vec_CNOT_proved` /
   `f_to_vec_CCX_proved` apply branch by branch and `conj_outer_product` lifts to the density.
   Deliberately not via `CircPairRail.dRev_superposition`: that theorem's per-branch coefficient
   is an existential unit phase `ω (F x)`, and a phase that differs between the two address
   branches would break exactly the equation being proved here.
4. `demoLab5_is_the_AND` — at the release the ancilla holds `ctrl ∧ addr` on every branch.  This
   is what makes the X-basis release legal, and it is a statement about the prefix.
5. `demoLab5_released_is_the_load` — the released label is `loadAt`, §3's circuit-free ideal.

Not proved: a channel theorem for the recorded release.  The template is
`RecordedRelease.ff_mxAtCell_records_and_releases` (§4) and `ff_mxAtCell_branchOnRecord` (§5),
which do this for the correction-free cell `X q`.
-/

section CoherentRelease

open FormalRV.Framework.BaseCom (c_equiv)
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease (measStep czBody)

/-- **THE SHIPPED LOWERING AT THE DEMO POINT.**  Compare `demoComOLD`: the last three nodes are
`H 1 ; meas 1 (X 4) cskip ; meas 4 (H 0 ; CNOT 3 0 ; H 0 ; X 1) cskip` where the old one had two
`resetCell`s on wire `1`.  Everything before the release is IDENTICAL — literally `demoPreComOLD`.

The record base is the program's own qubit width `ctrl + 1 = 4`, so

* the recording node is `Com.meas 1 (embedU (X 4)) cskip` — it flips wire 4, a private record
  slot, on outcome `1`;
* the guard node is `Com.meas 4 … cskip` — it measures wire 4;
* the correction body `H 0 ; CNOT 3 0 ; H 0` is `czBody (lit 3) (lit 0)`, whose `0` is
  `addrBase`.

`demoRelease_records_into_a_private_slot` states this shape from the elaborate. -/
noncomputable def demoCom : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip Com.cskip)
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
              (Com.useq (Com.embedU (BaseUCom.H 1))
                (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 4)) Com.cskip)
                  (Com.meas 4
                    (Com.useq
                      (Com.useq (Com.embedU (BaseUCom.H 0))
                        (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
                      (Com.embedU (BaseUCom.X 1)))
                    Com.cskip))))))))

/-- **PROVED — `demoCom` IS THE CANONICAL PATH'S OWN OUTPUT.**  `rfl` on `elab → lower`. -/
theorem demoCom_is_the_lowering : lookupLower demoTbl 5 1 1 0 1 2 1 3 = some demoCom := rfl

/-- **PROVED — THE ANTI-LOOKALIKE ANCHOR.**  The elaborate's release is EXACTLY the term the
frozen adapter column reasons about, parentheses included.  `MeasuredRelease.lean` §4 records that
this is the check a previous lane got wrong. -/
theorem demo_release_is_measStep :
    lookupElab demoTbl 1 1 0 1 2 1 3
      = Circ.seq (Circ.X (GExpr.lit 3))
          (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
            (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
              (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                (Circ.seq (Circ.seq Circ.skip Circ.skip)
                  (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                    (measStep (GExpr.lit 1) (GExpr.lit 4)
                      (czBody (GExpr.lit 3) (GExpr.lit 0)))))))) := rfl

/-- The release cell, as a `BaseCom` subterm of `demoCom`. -/
noncomputable def demoRelease : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.H 1))
    (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 4)) Com.cskip)
      (Com.meas 4
        (Com.useq
          (Com.useq (Com.embedU (BaseUCom.H 0))
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
          (Com.embedU (BaseUCom.X 1)))
        Com.cskip))

theorem demoRelease_is_the_lowering :
    (measStep (GExpr.lit 1) (GExpr.lit 4) (czBody (GExpr.lit 3) (GExpr.lit 0))).toBaseCom
      (lookupAenv demoTbl) 5 demoEnv 0 = some demoRelease := rfl

/-- **PROVED — AT THE SHIPPED DEMO CONFIGURATION THE RELEASE RECORDS INTO A PRIVATE SLOT,
ABOVE EVERY QUBIT BAND.**

**THIS THEOREM WAS `demoRelease_records_into_the_address_band`, AND IT IS NOT MERELY RENAMED —
IT IS REFUTED BY THE REPAIR.**  It read, and PROVED, this conjunction:

    lookupElab demoTbl 1 1 0 1 2 1 3 = … (measStep (lit 1) (lit 0) (czBody (lit 3) (lit 0))) …
      ∧ (0 ≤ 0 ∧ (0:Nat) < 0 + 1)                       -- slot `0` is in the address band [0,1)
      ∧ demoRelease = … (meas 1 (embedU (X 0))) ; (meas 0 …) …

Its second conjunct said the record slot lay INSIDE the address band, and its third exhibited the
lowered nodes that flipped and then measured wire `0` = `addrBase`.  Both are now FALSE: the record
base is `ctrl + 1 = 4` and `measStep`'s second argument is `GExpr.lit 4`.  The statement is
therefore replaced, in place, by the fact that the aliasing is GONE — same three-part shape, so the
two can be diffed:

* the elaborate's release names record slot `4` (`demo_release_is_measStep`, whose `measStep`'s
  second argument is `GExpr.lit 4`);
* `4` is ABOVE the whole qubit footprint `[0, ctrl] = [0, 3]` — that is the arithmetic conjunct,
  and it is what the old one denied;
* consequently the lowered recording node is `Com.meas 1 (embedU (X 4)) cskip` and the guard node
  is `Com.meas 4 … cskip`.  The correction body still names wire `0`, because that `0` is
  `addrBase` and always was.

It never WAS a defect of the gadget.  `unaryQROMSegCoh` records into `cb + 2^d − 2`, correct
relative to a record base that misses the qubit bands; the demo point used to inherit `cb = 0` from
`lookupEnv`, where it was pinned BECAUSE IT USED TO BE DEAD.  The repair was to the record-base
CONVENTION (`c[j]` is wire `qubits + j`), not to a frozen gadget — exactly as the old docstring
predicted. -/
theorem demoRelease_records_into_a_private_slot :
    lookupElab demoTbl 1 1 0 1 2 1 3
        = Circ.seq (Circ.X (GExpr.lit 3))
            (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
              (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
                (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                  (Circ.seq (Circ.seq Circ.skip Circ.skip)
                    (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                      (measStep (GExpr.lit 1) (GExpr.lit 4)
                        (czBody (GExpr.lit 3) (GExpr.lit 0))))))))
      ∧ ¬ (0 ≤ 4 ∧ (4:Nat) < 0 + 1)
      ∧ (3 : Nat) < 4
      ∧ demoRelease
          = Com.useq (Com.embedU (BaseUCom.H 1))
              (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 4)) Com.cskip)
                (Com.meas 4
                  (Com.useq
                    (Com.useq (Com.embedU (BaseUCom.H 0))
                      (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
                    (Com.embedU (BaseUCom.X 1)))
                  Com.cskip)) :=
  ⟨demo_release_is_measStep, by omega, by omega, rfl⟩

/-- **PROVED — `LookupW` NOW CONSTRAINS THE RECORD BAND, AND THE GAP IS CLOSED.**

**THIS THEOREM WAS `LookupW_says_nothing_about_the_record_band`, AND IT ASSERTED A GAP.**  It
read, and PROVED,

    LookupW demoTbl 4 1 1 0 1 2 1 3
      ∧ Circ.measSlots (lookupElab demoTbl 1 1 0 1 2 1 3) demoEnv (lookupAenv demoTbl) = [0]
      ∧ (0 ≤ 0 ∧ (0:Nat) < 0 + 1)

— *"the demo configuration IS `LookupW`-well-formed and its record slot `0` IS inside the address
band, so the two are jointly satisfiable and the missing clause is real rather than
hypothetical"*.  Its docstring proposed a `posBase + posStride·W + 1 ≤ cb`-style disjointness
clause and deferred it, because `lookupW`/`cleanInput` are read by
`FormalRV/QParamSpec/LookupStructure.lean` too.

**ALL THREE CONJUNCTS ARE NOW FALSE, and each for a different reason** — which is why this is a
restatement and not a repoint:
1. `LookupW demoTbl 4 …` is false: `hdim` now demands `ctrl + 2^d = 3 + 2 ≤ dim`, so the demo
   width is `5`.
2. `measSlots … = [0]` is false: MEASURED, it is `[4]` — the record base is `ctrl + 1`.
3. `0 ≤ 0 ∧ 0 < 1` is still true of `0`, but `0` is no longer the slot.

What replaces it is the CLOSURE, in the same inhabitation shape: the demo point is admissible, its
record band is exactly the singleton `[4]`, that slot is above the qubit footprint, and `hdim`
is what forces the register to be wide enough to hold it.  The disjointness the old docstring
asked for is now STRUCTURAL, not a hypothesis: the record base IS the qubit width, so no layout can
produce an overlap.  What `LookupW` still has to SAY is only that `dim` reaches the top of the
band — and that is `hdim`. -/
theorem LookupW_constrains_the_record_band :
    LookupW demoTbl 5 1 1 0 1 2 1 3
      ∧ Circ.measSlots (lookupElab demoTbl 1 1 0 1 2 1 3) demoEnv (lookupAenv demoTbl) = [4]
      ∧ ¬ (0 ≤ 4 ∧ (4:Nat) < 0 + 1)
      ∧ (∀ (tbl : List Nat) (dim d W ab nb pb ps ctrl : Nat),
          LookupW tbl dim d W ab nb pb ps ctrl → ctrl + 2 ^ d ≤ dim) :=
  ⟨lookupW_is_inhabited.1, rfl, by omega, fun _ _ _ _ _ _ _ _ _ h => h.hdim⟩

/-- **PROVED — THE SPLIT IS DEFINITIONAL**, and the prefix is the OLD one verbatim. -/
theorem demoCom_splits (ρ : DensityMat 5) :
    c_eval demoCom ρ = c_eval demoRelease (c_eval demoPreComOLD ρ) := rfl

/-! #### The six branch labels the reversible prefix walks through -/

/-- The input label on address branch `k`. -/
def demoLab0 (f : Nat → Bool) (k : Nat) : Nat → Bool := writeAddr 0 1 k f
/-- …after `X 3` (the program's `X(ctrl)`). -/
def demoLab1 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab0 f k) 3 (!(demoLab0 f k) 3)
/-- …after `CCX 3 0 1` (the unary node). -/
def demoLab2 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab1 f k) 1 (xor (demoLab1 f k 1) (demoLab1 f k 3 && demoLab1 f k 0))
/-- …after the `T[1] = 1` leaf's `CX 1 2`. -/
def demoLab3 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab2 f k) 2 (xor (demoLab2 f k 2) (demoLab2 f k 1))
/-- …after the first `CX 3 1`. -/
def demoLab4 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab3 f k) 1 (xor (demoLab3 f k 1) (demoLab3 f k 3))
/-- …after the second `CX 3 1` — the label the release sees. -/
def demoLab5 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab4 f k) 1 (xor (demoLab4 f k 1) (demoLab4 f k 3))

/-- The two-branch superposition carried by a label family. -/
noncomputable def demoVec (h : Nat → (Nat → Bool)) (α : Nat → ℂ) :
    Matrix (Fin (2 ^ 5)) (Fin 1) ℂ :=
  ∑ k ∈ Finset.range 2, α k • f_to_vec 5 (h k)

/-- A PERMUTATION moves every branch and touches no amplitude. -/
private theorem demoPush (U : BaseUCom 5) (h h' : Nat → (Nat → Bool)) (α : Nat → ℂ)
    (hU : ∀ k, uc_eval U * f_to_vec 5 (h k) = f_to_vec 5 (h' k)) :
    uc_eval U * demoVec h α = demoVec h' α := by
  show uc_eval U * (∑ k ∈ Finset.range 2, α k • f_to_vec 5 (h k)) = _
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.mul_smul, hU k])

/-- …and conjugation by it keeps the state PURE. -/
private theorem demoStepU (U : BaseUCom 5) (ψ ψ' : Matrix (Fin (2 ^ 5)) (Fin 1) ℂ)
    (h : uc_eval U * ψ = ψ') :
    c_eval (Com.embedU U) (ψ * ψᴴ) = ψ' * ψ'ᴴ := by
  show uc_eval U * (ψ * ψᴴ) * (uc_eval U)ᴴ = _
  rw [conj_outer_product, h]

/-- **PROVED — THE REVERSIBLE PREFIX TRANSPORTS THE SUPERPOSITION, WITH ITS AMPLITUDES AND
WITHOUT A PHASE.**  Not `dRev_superposition`: that gives an EXISTENTIAL per-branch unit phase
`ω (F x)`, and a phase differing between the two address branches would falsify the capstone.  Every
factor here is `embedU` of a permutation, so the coefficient is `1` by construction. -/
theorem demoPrefix_transports_the_superposition (α : Nat → ℂ) (f : Nat → Bool) :
    c_eval demoPreComOLD (demoVec (demoLab0 f) α * (demoVec (demoLab0 f) α)ᴴ)
      = demoVec (demoLab5 f) α * (demoVec (demoLab5 f) α)ᴴ := by
  have h1 : uc_eval (BaseUCom.X 3 : BaseUCom 5) * demoVec (demoLab0 f) α
      = demoVec (demoLab1 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_X_uc_eval 5 3 (by norm_num) _)
  have h2 : uc_eval (BaseUCom.CCX 3 0 1 : BaseUCom 5) * demoVec (demoLab1 f) α
      = demoVec (demoLab2 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CCX_proved 5 3 0 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _)
  have h3 : uc_eval (BaseUCom.CNOT 1 2 : BaseUCom 5) * demoVec (demoLab2 f) α
      = demoVec (demoLab3 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CNOT_proved 5 1 2 _ (by norm_num) (by norm_num)
      (by norm_num))
  have h4 : uc_eval (BaseUCom.CNOT 3 1 : BaseUCom 5) * demoVec (demoLab3 f) α
      = demoVec (demoLab4 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CNOT_proved 5 3 1 _ (by norm_num) (by norm_num)
      (by norm_num))
  have h5 : uc_eval (BaseUCom.CNOT 3 1 : BaseUCom 5) * demoVec (demoLab4 f) α
      = demoVec (demoLab5 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CNOT_proved 5 3 1 _ (by norm_num) (by norm_num)
      (by norm_num))
  show c_eval (Com.embedU (BaseUCom.CNOT 3 1))
      (c_eval (Com.useq Com.cskip Com.cskip)
        (c_eval (Com.embedU (BaseUCom.CNOT 3 1))
          (c_eval (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
            (c_eval (Com.embedU (BaseUCom.CCX 3 0 1))
              (c_eval (Com.embedU (BaseUCom.X 3))
                (demoVec (demoLab0 f) α * (demoVec (demoLab0 f) α)ᴴ)))))) = _
  rw [demoStepU _ _ _ h1, demoStepU _ _ _ h2]
  show c_eval (Com.embedU (BaseUCom.CNOT 3 1))
      (c_eval (Com.useq Com.cskip Com.cskip)
        (c_eval (Com.embedU (BaseUCom.CNOT 3 1))
          (c_eval (Com.embedU (BaseUCom.CNOT 1 2))
            (demoVec (demoLab2 f) α * (demoVec (demoLab2 f) α)ᴴ)))) = _
  rw [demoStepU _ _ _ h3]
  show c_eval (Com.embedU (BaseUCom.CNOT 3 1))
      (c_eval (Com.embedU (BaseUCom.CNOT 3 1))
        (demoVec (demoLab3 f) α * (demoVec (demoLab3 f) α)ᴴ)) = _
  rw [demoStepU _ _ _ h4, demoStepU _ _ _ h5]

/-- **PROVED — THE RELEASE IS LEGAL: the ancilla holds `ctrl ∧ addr` on EVERY branch.**  This is
`measANDUncompute_perfect`'s hypothesis, and it is the reason a Z-basis reset is tempting and
wrong: the wire is a genuine AND of two wires the state is superposed over.
`measANDUncompute_perfect` does not apply to the recorded release (§10a-ter), but this statement is
about the prefix, and it is the hypothesis any channel theorem for the recorded cell needs in
exactly this form. -/
theorem demoLab5_is_the_AND (f : Nat → Bool) (hf1 : f 1 = false) (hf3 : f 3 = false) (k : Nat) :
    demoLab5 f k 1 = (demoLab5 f k 3 && demoLab5 f k 0) := by
  simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update, hf1, hf3]

/-- **PROVED — AND THE RELEASED LABEL IS §3's CIRCUIT-FREE IDEAL**, on both address branches:
address band still `k`, target band XORed with `T[k]`, ancilla back to `|0⟩`, held control `|1⟩`. -/
theorem demoLab5_released_is_the_load (f : Nat → Bool) (hf1 : f 1 = false) (hf3 : f 3 = false)
    (k : Nat) (hk : k < 2) :
    update (demoLab5 f k) 1 false = loadAt demoTbl 1 1 0 2 1 3 k f := by
  interval_cases k <;>
  · funext w
    match w with
    | 0 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | 1 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | 2 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | 3 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | (n+4) => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]

/-! #### §10a-ter-bis. `S` at the demo point: what is claimed and what is missing

This file does not claim `c_eval demoCom (pureVec 5 (inVec …)) = pureVec 5 (outVec …)` or
`lookupS 1 demoTbl 4 demoEnv demoCom`.  Both are false: `Circ` puts record slots and qubit wires in
one index space, so the receipt is a wire of the same register, and the release's output is a
rank-two cq state (two half-weight branches on the same data label, differing exactly on the
record wire), while `lookupS` demands the rank-one `pureVec (outVec …)` in which that wire reads
`f`'s value.  The release is `measBitUncompute` plus a recorded outcome, and no `c_equiv` absorbs
the set wire, so `measANDUncompute_perfect` gives no route either.  `lookupS_recorded` (§4-bis) is
the record-sliced reading that a recording release can satisfy.

At the demo point: the refutation of the superseded program (§10a-bis) is proved; the shipped
program's `lookupS` is refuted by `LookupStructure.lookupS_fails_at_the_shipped_lowering`, on the
record, not on the layout; there is no positive result.  `lookup_S_stands_open` below records this
as a theorem.

Toward `lookupS_recorded`:

* The well-formedness it needs is in place: the record band is in `LookupW`
  (`hdim : ctrl + 2^d ≤ dim`) and record cleanliness in `cleanInput` (third conjunct) —
  `RecordedRelease.ff_mxAtCell_records_and_releases`'s `hclear`/`hne`, both load-bearing; `hne`
  is structural here, since the record base is the qubit width.  The demo layout is
  `addrBase = 0, ancBase = 1, posBase = 2, ctrl = 3`, at `dim = 5`.
* Not proved: the recorded release's channel on the two-branch superposition, following
  `RecordedRelease` §3–§5 (`h_branch_density`, then `recSlice`), with `czBody_c_equiv_embedU_CZ`
  collapsing the `H ; CX ; H` correction to one `embedU (CZ 3 0)`.  The `d = 1` basis-state half is
  `LookupStructure.demoRelease_on_basis`, and it has the shape `ff_mxAtCell_records_and_releases`
  wants — the two branches share their data label and differ only on wire `4`.  The superposition
  version and every `d ≥ 2` are missing.

The missing object is an off-diagonal (pair-strength) channel theorem for the recorded release,
carrying `outerOf g h` and not only `pureOf g`: `lookupS_recorded`'s content is the cross-address
coherences, and even the `d = 1` demo instance needs it, because the two address branches differ on
the ancilla wire the release measures.  A unitary-conjugation result for a release that writes no
private record wire would be a statement about a different circuit. -/

/-- **The `S` column at the demo point: refutations, and no positive result.**

The first conjunct: the superseded lowering fails `lookupS`.  The second: the two lowerings are
different objects, so that refutation is not a statement about the shipped one.  The third: the
superseded lowering fails `lookupS_recorded` too — the negative control that keeps the record's
`S` field from being satisfiable for free.

The shipped lowering's `lookupS` is refuted downstream, by
`LookupStructure.lookupS_fails_at_the_shipped_lowering` (and `lookupS_holds_is_refuted_at_demoTbl`
reads `¬ S_holds` off it); "stands open" refers to `lookupS_recorded`, which is unproved at every
point, of the shipped lowering and in general. -/
theorem lookup_S_stands_open :
    ¬ lookupS 1 demoTbl 5 demoEnv demoComOLD ∧ demoCom ≠ demoComOLD
      ∧ ¬ lookupS_recorded 1 demoTbl 5 demoEnv demoComOLD :=
  ⟨lookupS_fails_at_the_old_lowering, by simp [demoCom, demoComOLD],
    lookupS_recorded_fails_at_the_old_lowering⟩

end CoherentRelease

end FormalRV.Examples.Lookup.Spec
