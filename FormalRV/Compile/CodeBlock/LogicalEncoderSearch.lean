import FormalRV.Compile.CodeBlock.CodeBlockProducer

/-!
# Generating signed local encoders from declarations

This module generates signed local encoders from code declarations. It projects one computational seed into
the joint `+1` eigenspace of the stabilizers and declared logical Zs (`zeroColumn`), then applies the
declared logical Xs to enumerate logical basis columns (`column`, `candidate`); this retains phases that
plain projected seeds cannot express. `searchSeeds` and `generate` search the seeds, and every candidate
passes the complete existing certifier (`searchSeeds_complete`, `generate_complete_of_candidate`,
`generate_complete_of_receipt`). Universal mathematical seed existence for every valid declaration is a
separate coverage obligation.
-/

namespace FormalRV.Compile.LogicalEncoderSearch

/- Universal declaration-level coverage is now proved in `LogicalEncoderComplete.generate_iff`.
The candidate/receipt-based lemmas in this producer module remain useful intermediate results. -/

open FormalRV.QParamQEC.Syntax CertifiedCodeBlock CodeInterpretation
open FastEncodingCompleteness
open scoped BigOperators

def zeroColumn (code : CodeBlock) (seed : Fin (2 ^ code.n)) :=
  projector code.n (code.stabs ++ code.logZ) seed

def column (code : CodeBlock) (seed : Fin (2 ^ code.n)) (logical : Fin (2 ^ code.k)) :=
  code.logX.zipIdx.foldl (fun previous entry ↦
    if logical.val.testBit entry.2 then action code.n (denseOper code.n entry.1) previous
    else previous) (zeroColumn code seed)

def candidate (code : CodeBlock) (seed : Fin (2 ^ code.n)) : Amplitudes code :=
  let zero := zeroColumn code seed
  let columns := Vector.ofFn fun j : Fin (2 ^ code.k) ↦
    let v := column code seed j
    Vector.ofFn fun i : Fin (2 ^ code.n) ↦ values v i
  { normSquared := (∑ i : Fin (2 ^ code.n),
      let a := values zero i
      a.re * a.re + a.im * a.im).toNat
    amplitudes := fun i j ↦ (columns.get j).get i }

def searchSeeds (code : CodeBlock) (rank : CodeRankCertificate.Witness code) :
    List (Fin (2 ^ code.n)) → Except String (Certificate code)
  | [] => .error "code certificate: no signed logical encoder candidate passed certification"
  | seed :: rest =>
      match certify code rank (candidate code seed) with
      | .ok receipt => .ok receipt
      | .error _ => searchSeeds code rank rest

/-- No rank, normalization or computational-basis seed is supplied by the caller. -/
def generate (code : CodeBlock) : Except String (Certificate code) :=
  match CodeRankSearch.search code (code.n - code.k) with
  | none => .error "code certificate: declared logical count disagrees with binary rank"
  | some rank => searchSeeds code rank.val (List.finRange (2 ^ code.n))

variable {code : CodeBlock}

theorem searchSeeds_complete (rank : CodeRankCertificate.Witness code)
    (seeds : List (Fin (2 ^ code.n))) (seed : Fin (2 ^ code.n)) (hs : seed ∈ seeds)
    (hc : (certify code rank (candidate code seed)).isOk = true) :
    (searchSeeds code rank seeds).isOk = true := by
  induction seeds with
  | nil => simp at hs
  | cons first rest ih =>
      simp only [searchSeeds]
      split
      · rfl
      · rename_i err he
        rcases List.mem_cons.mp hs with rfl | hm
        · rw [he] at hc
          exact False.elim (Bool.false_ne_true hc)
        · exact ih hm

/-- An explicit candidate suffices for the finite search. This does not assume or claim that
every mathematically valid code has such a candidate; that is the remaining coverage theorem. -/
theorem generate_complete_of_candidate (code : CodeBlock)
    (hr : (CodeRankSearch.search code (code.n - code.k)).isSome = true)
    (seed : Fin (2 ^ code.n))
    (hc : (certify code ((CodeRankSearch.search code (code.n - code.k)).get hr).val
      (candidate code seed)).isOk = true) : (generate code).isOk = true := by
  unfold generate
  split
  · rename_i he
    simp [he] at hr
  · rename_i rank he
    apply searchSeeds_complete rank.val _ seed (List.mem_finRange seed)
    simpa [he] using! hc

theorem generate_complete_of_receipt (c : Certificate code) (seed : Fin (2 ^ code.n))
    (hc : c.encoding.encoder.witness = candidate code seed) : (generate code).isOk = true := by
  have hcount := c.rank.rank_correct
  have hr := (CodeRankSearch.search_complete code (code.n - code.k)).mpr (by omega)
  apply generate_complete_of_candidate code hr seed
  have ha := CodeBlockProducer.withAmplitudes_complete c
  rw [hc] at ha
  unfold CodeBlockProducer.withAmplitudes at ha
  split at ha
  · rename_i he
    simp [he] at hr
  · rename_i rank he
    simpa [he] using! ha

#verify_clean candidate
#verify_clean generate
#verify_clean searchSeeds_complete
#verify_clean generate_complete_of_candidate
#verify_clean generate_complete_of_receipt

end FormalRV.Compile.LogicalEncoderSearch
