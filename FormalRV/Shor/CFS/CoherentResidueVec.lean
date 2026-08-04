/-
  FormalRV.Shor.CFS.CoherentResidueVec — Milestone 4 (enabler): the gap-independence infrastructure
  for the numP-fold that assembles the full coherent residue vector.

  ## The M4 layout obstacle (surfaced — like the M2 `ModNMulReady` catch)

  The numP-fold must place each per-prime `coherentResidueSeq` at residue block base
  `accSpan accBits + j·residueWidth` (residueFold's bases, for M5-readiness), with ONE SHARED `|e⟩`
  register above all blocks (at `gidney25Dim = accSpan + numP·residueWidth`, matching
  `selectTruncEHModexpOf`).  Since `residueWidth = modNMulFootprint` (the multiply block exactly fills a
  residue slot), block `j`'s local `coherentResidueSeq` reads `|e⟩` at RELATIVE offset
  `(numP−j)·residueWidth` — far above its own footprint — leaving a GAP `[footprint, (numP−j)·residueWidth)`
  that, in the numP-block state, is filled by the OTHER residue blocks' data (not `false`, as
  `residueInitState` has).  So `coherentResidueSeq_correct` (stated for `residueInitState`) does NOT
  apply verbatim to a block's local view inside the vector.

  ## The resolution (this file): gap-independence

  `coherentResidueSeq` provably `Avoids` every gap wire (it only touches its own footprint
  `[0, footprint)`, the flags `eBase+k`, and the ancilla — reusing Milestone-1's
  `windowedModNMulInPlace_avoids`).  With the general frame congruence `applyNat_eq_of_avoids`, the
  block's output on `[0, footprint)` is therefore INDEPENDENT of the gap — so the per-prime residue is
  the same whether the gap holds `false` (`residueInitState`) or the other blocks' data (the vector
  state).  This is the load-bearing enabler; the full numP-fold + grounding + cross-block frame +
  numP=2 concrete witness build on it (Milestone 4b).

  ## Reuse

    * `windowedModNMulInPlace_avoids` (Milestone 1) — the multiply avoids wires ≥ footprint.
    * `Avoids`/`applyNat_avoids` (`CoherentControl.lean`) — the frame primitives.

  No `sorry`/`admit`/`native_decide`/new axioms.  New file; no existing decl modified.
-/
import FormalRV.Shor.CFS.CoherentResidueFold
import FormalRV.Shor.CFS.CoherentSelect

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit

/-! ## §1. General frame congruence: outputs agree off any avoided set. -/

/-- **If `g` avoids every wire in `P` and two inputs agree off `P`, their outputs agree off `P`.**
    The general frame congruence — a gate's action off its untouched region depends only on the
    input off that region.  (Note the `¬ P q` restriction on the conclusion: the avoided wires
    themselves are simply passed through and may still differ.) -/
theorem applyNat_eq_of_avoids (P : Nat → Prop) :
    ∀ (g : Gate) (f f' : Nat → Bool),
      (∀ q, P q → Avoids q g) → (∀ q, ¬ P q → f q = f' q) →
      ∀ q, ¬ P q → Gate.applyNat g f q = Gate.applyNat g f' q
  | Gate.I, f, f', _, hagree, q, hq => hagree q hq
  | Gate.X t, f, f', havoid, hagree, q, hq => by
      have hnt : ¬ P t := fun hp => (havoid t hp) rfl
      simp only [Gate.applyNat, update]
      by_cases h : q = t
      · rw [if_pos h, if_pos h, hagree t hnt]
      · rw [if_neg h, if_neg h, hagree q hq]
  | Gate.CX c t, f, f', havoid, hagree, q, hq => by
      have hnc : ¬ P c := fun hp => (havoid c hp).1 rfl
      have hnt : ¬ P t := fun hp => (havoid t hp).2 rfl
      simp only [Gate.applyNat, update]
      by_cases h : q = t
      · rw [if_pos h, if_pos h, hagree t hnt, hagree c hnc]
      · rw [if_neg h, if_neg h, hagree q hq]
  | Gate.CCX a b t, f, f', havoid, hagree, q, hq => by
      have hna : ¬ P a := fun hp => (havoid a hp).1 rfl
      have hnb : ¬ P b := fun hp => (havoid b hp).2.1 rfl
      have hnt : ¬ P t := fun hp => (havoid t hp).2.2 rfl
      simp only [Gate.applyNat, update]
      by_cases h : q = t
      · rw [if_pos h, if_pos h, hagree t hnt, hagree a hna, hagree b hnb]
      · rw [if_neg h, if_neg h, hagree q hq]
  | Gate.seq g₁ g₂, f, f', havoid, hagree, q, hq => by
      show Gate.applyNat g₂ (Gate.applyNat g₁ f) q = Gate.applyNat g₂ (Gate.applyNat g₁ f') q
      exact applyNat_eq_of_avoids P g₂ (Gate.applyNat g₁ f) (Gate.applyNat g₁ f')
        (fun q' hp => (havoid q' hp).2)
        (fun q' hq' => applyNat_eq_of_avoids P g₁ f f' (fun q'' hp => (havoid q'' hp).1) hagree q' hq')
        q hq

/-! ## §2. The coherent residue circuits avoid off-footprint wires (reusing `controlGate_avoids`). -/

/-- The single coherent step avoids any wire at/above the footprint other than its flag/ancilla —
    from the EXISTING `controlGate_avoids` (`CoherentSelect.lean:26`) + Milestone-1's
    `windowedModNMulInPlace_avoids`.  (No re-proof: `controlGate_avoids` already exists.) -/
theorem coherentMulStep_avoids (w bits a ainv pj numWin flag anc q : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits)
    (hq : modNMulFootprint w bits numWin ≤ q) (hf : q ≠ flag) (ha : q ≠ anc) :
    Avoids q (coherentMulStep w bits a ainv pj numWin flag anc) :=
  controlGate_avoids flag anc q hf ha _
    (windowedModNMulInPlace_avoids w bits a ainv pj numWin q hw hbits hq)

/-- **★ GAP-INDEPENDENCE ★.**  The per-prime residue fold avoids every wire at/above the footprint
    that is neither the shared ancilla nor one of the `|e⟩` flags `eBase+k`.  In the numP-vector, the
    "gap" between a block's footprint and the shared `|e⟩` register consists exactly of such wires, so
    the block's residue output is independent of what the other blocks put there. -/
theorem coherentResidueSeqUpto_avoids (w bits pj numWin g N eBase anc q : Nat) (ainv : Nat → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hq : modNMulFootprint w bits numWin ≤ q)
    (hqanc : q ≠ anc) (hqflag : ∀ k, q ≠ eBase + k) :
    ∀ n, Avoids q (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
  | 0 => trivial
  | n + 1 => by
      have hsplit : coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv (n + 1)
          = Gate.seq (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
              (coherentMulStep w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc) := by
        unfold coherentResidueSeqUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsplit]
      exact ⟨coherentResidueSeqUpto_avoids w bits pj numWin g N eBase anc q ainv hw hbits hq hqanc
          hqflag n,
        coherentMulStep_avoids w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc q hw hbits
          hq (hqflag n) hqanc⟩

theorem coherentResidueSeq_avoids (w bits pj numWin g N M eBase anc q : Nat) (ainv : Nat → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hq : modNMulFootprint w bits numWin ≤ q)
    (hqanc : q ≠ anc) (hqflag : ∀ k, q ≠ eBase + k) :
    Avoids q (coherentResidueSeq w bits pj numWin g N M eBase anc ainv) :=
  coherentResidueSeqUpto_avoids w bits pj numWin g N eBase anc q ainv hw hbits hq hqanc hqflag M

/-! ## §3. Non-degenerate witness: a genuine gap wire is avoided.

Two residue blocks at bases `19` and `38` (pitch `residueWidth = footprint = 19` for `w=2,numWin=2,
bits=4`), shared `|e⟩` at `57`.  Block 0's `coherentResidueSeq` uses relative `eBase = 38` (→ absolute
`57`); wire `q = 20` lies in block 0's GAP `[19, 38)` (it is block 1's territory) — and is avoided. -/

example : Avoids 20 (coherentResidueSeq 2 4 5 2 2 9 3 38 60 (fun k => [3, 4, 3].getD k 0)) :=
  coherentResidueSeq_avoids 2 4 5 2 2 9 3 38 60 20 (fun k => [3, 4, 3].getD k 0)
    (by decide) (by decide) (by decide) (by decide) (fun k => by omega)

#verify_clean applyNat_eq_of_avoids
#verify_clean coherentMulStep_avoids
#verify_clean coherentResidueSeq_avoids

end FormalRV.CFS

#verify_clean FormalRV.CFS.coherentResidueSeqUpto_avoids
