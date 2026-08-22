/-
  FormalRV.QEC.Semantics.ProgramSimulation
  ────────────────────────────────────────
  **★★★ THE SQUARE, LIFTED TO THE REPOSITORY'S ACTUAL PPM PROGRAM SEMANTICS.**

  `SimSquare` proves the encoding commutes with one Gottesman update, and with a bare list of
  them.  A PPM PROGRAM is more than that: `PPM.Prog.run` threads an outcome stream, a classical
  trace, a Pauli frame and a magic audit through eight statement forms, two of which choose their
  measured axis ADAPTIVELY from earlier outcomes.  This module lifts the square to that.

      run c.n ω (encoded state) (compiled program)   ≡   encoded (run k ω state program)

  Three things make it go, and all three are facts about the encoding rather than about Shor:

  1. **The classical trace is shared.**  Only measurements append to `outs`, and a compiled
     program measures exactly where the source does, so the two traces stay equal — which is what
     lets `measureSel`'s adaptive choice be the SAME choice on both sides (`Rel.outs`).
  2. **The frame and the magic audit never touch the stabilizer**, so `frame`, `correct`,
     `correctQ`, `useT`, `useCCZ` carry no encoding obligation at all.
  3. **The outcome branch is invisible to the operator column** (`GA.apply_PPM_neg_ops`), so the
     `±1` branches are one case, not two.

  ## THE COMPILATION RELATION, AND WHY IT IS A RELATION

  `EncStmt` says "same control flow, encoded measurement axis".  It is a RELATION rather than a
  function because turning an encoded dense operator back into a sparse `PauliProduct` needs a
  dense→sparse round-trip that is not proved anywhere in the repository.  Stating it relationally
  costs nothing in strength — and §5 discharges the inhabitation question by EXHIBITING a
  compiled statement at `lp15` and checking it, so the hypothesis is not vacuous.

  ## ⚠ SCOPE

  Phase-blind, exactly as `SimSquare`: the conclusion equates the OPERATOR columns and the
  classical traces.  It does not equate Pauli frames (the encoded frame is a different object)
  and it does not reach the lattice-surgery merge.  See `SimSquare`'s header.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.SimSquare
import FormalRV.PPM.Semantics.ProgramSemantics
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.ProgSim

open FormalRV.Framework.PauliSem
open FormalRV.Framework.PPMOp
open FormalRV.PPM.Prog
open FormalRV.QEC
open FormalRV.QEC.Sym
open FormalRV.QEC.Semantics.Enc
open FormalRV.QEC.Semantics.GA
open FormalRV.QEC.Semantics.Sim

/-! ## §1. The encoded state depends only on the operator column. -/

/-- The encoding, on the operator column alone. -/
def encOps (n : Nat) (B : EncBasis) (l : List Pauli) : List Pauli :=
  opsOfSupports (encSupp n (xPart l) B.X) (encSupp n (zPart l) B.Z)

theorem encPauli_ops_eq (n : Nat) (B : EncBasis) (p : PauliString) :
    (encPauli n B p).ops = encOps n B p.ops := rfl

theorem map_encPauli_ops (n : Nat) (B : EncBasis) (L : StabilizerState) :
    (L.map (encPauli n B)).map (·.ops) = (L.map (·.ops)).map (encOps n B) := by
  rw [List.map_map, List.map_map]
  rfl

theorem encState_ops_congr (c : CSSCode) (B : EncBasis) (X Y : StabilizerState)
    (h : X.map (·.ops) = Y.map (·.ops)) :
    (encState c B X).map (·.ops) = (encState c B Y).map (·.ops) := by
  unfold encState
  rw [List.map_append, List.map_append, map_encPauli_ops, map_encPauli_ops, h]

/-! ## §2. ★ THE SQUARE, IN THE FORM THE PROGRAM SEMANTICS NEEDS.

Both outcome branches, and starting from any state merely ops-equal to an encoded one. -/

theorem square_branch {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k) (hc : Compat c B)
    (est : StabilizerState) (log : StabilizerState) (P : PauliString)
    (hR : est.map (·.ops) = (encState c B log).map (·.ops))
    (hlog : ∀ g ∈ log, g.ops.length = k) (hP : P.ops.length = k) (o : Bool) :
    (if o then apply_PPM_neg est (encPauli c.n B P)
     else apply_PPM_pos est (encPauli c.n B P)).map (·.ops)
      = (encState c B (if o then apply_PPM_neg log P else apply_PPM_pos log P)).map (·.ops) := by
  have hcore : (apply_PPM_pos est (encPauli c.n B P)).map (·.ops)
      = (encState c B (apply_PPM_pos log P)).map (·.ops) := by
    rw [apply_PPM_pos_congr_ops est (encState c B log) (encPauli c.n B P) hR]
    exact sim_square_ops hw hc log P hlog hP
  cases o with
  | false => exact hcore
  | true =>
      show (apply_PPM_neg est (encPauli c.n B P)).map (·.ops)
             = (encState c B (apply_PPM_neg log P)).map (·.ops)
      rw [apply_PPM_neg_ops, hcore]
      exact (encState_ops_congr c B _ _ (apply_PPM_neg_ops log P)).symm

/-- Widths survive a step, in either branch. -/
theorem widths_step (log : StabilizerState) (P : PauliString) (k : Nat)
    (hlog : ∀ g ∈ log, g.ops.length = k) (hP : P.ops.length = k) (o : Bool) :
    ∀ g ∈ (if o then apply_PPM_neg log P else apply_PPM_pos log P), g.ops.length = k := by
  cases o with
  | false => exact apply_PPM_pos_widths log P k hlog hP
  | true =>
      show ∀ g ∈ apply_PPM_neg log P, g.ops.length = k
      intro g hg
      obtain ⟨h', hh', he⟩ := apply_PPM_ops_mem (s := log) (P := P) hg
      rw [← he]
      exact apply_PPM_pos_widths log P k hlog hP h' hh'

/-! ## §3. ★★ THE COMPILATION RELATION.

An inductive rather than a match: eight constructors, so `cases` gives eight goals and the 56
mismatched pairs never appear. -/

/-- `EncStmt k c B s t` — `t` is the compiled image of `s`: identical control flow, and every
measured axis replaced by its encoded image.  Statements that do not touch the stabilizer carry
no obligation beyond matching shape. -/
inductive EncStmt (k : Nat) (c : CSSCode) (B : EncBasis) : PPMStmt → PPMStmt → Prop
  | measure (d : CVar) (P Q : PauliProduct)
      (hQ : Q.toDense c.n = encPauli c.n B (P.toDense k)) :
      EncStmt k c B (.measure d P) (.measure d Q)
  | measureSel (sel : List CVar) (d : CVar) (Pt Pe Qt Qe : PauliProduct)
      (ht : Qt.toDense c.n = encPauli c.n B (Pt.toDense k))
      (he : Qe.toDense c.n = encPauli c.n B (Pe.toDense k)) :
      EncStmt k c B (.measureSel sel d Pt Pe) (.measureSel sel d Qt Qe)
  | measureSel2 (s1 s2 : List CVar) (d : CVar)
      (P00 P01 P10 P11 Q00 Q01 Q10 Q11 : PauliProduct)
      (h00 : Q00.toDense c.n = encPauli c.n B (P00.toDense k))
      (h01 : Q01.toDense c.n = encPauli c.n B (P01.toDense k))
      (h10 : Q10.toDense c.n = encPauli c.n B (P10.toDense k))
      (h11 : Q11.toDense c.n = encPauli c.n B (P11.toDense k)) :
      EncStmt k c B (.measureSel2 s1 s2 d P00 P01 P10 P11)
                    (.measureSel2 s1 s2 d Q00 Q01 Q10 Q11)
  | frame (P Q : PauliProduct) : EncStmt k c B (.frame P) (.frame Q)
  | correct (par : List CVar) (a b a' b' : PauliProduct) :
      EncStmt k c B (.correct par a b) (.correct par a' b')
  | correctQ (mons : List (List CVar)) (a b a' b' : PauliProduct) :
      EncStmt k c B (.correctQ mons a b) (.correctQ mons a' b')
  | useT (q q' : Nat) : EncStmt k c B (.useT q) (.useT q')
  | useCCZ (a b d a' b' d' : Nat) :
      EncStmt k c B (.useCCZ a b d) (.useCCZ a' b' d')
  /-- ★ A record compiles to ITSELF — both indices, not merely the same shape.  `frame`/`correct`
  above may differ in their Pauli arguments because those are frame bookkeeping; a record names
  SLOTS, and a compiler free to renumber them could redirect an algorithm's answer. -/
  | record (d s : Nat) : EncStmt k c B (.record d s) (.record d s)

/-- A compiled program: statement by statement. -/
def EncProg (k : Nat) (c : CSSCode) (B : EncBasis) (p q : PPMProg) : Prop :=
  List.Forall₂ (EncStmt k c B) p q

/-- The simulation invariant: shared classical trace, encoded stabilizer, logical widths. -/
structure Rel (c : CSSCode) (B : EncBasis) (k : Nat) (est lst : ExecState) : Prop where
  outs   : est.outs = lst.outs
  stab   : est.stab.map (·.ops) = (encState c B lst.stab).map (·.ops)
  widths : ∀ g ∈ lst.stab, g.ops.length = k
  /-- ★★ **THE ANSWERS AGREE.**  `recs` is the HIGHER PROGRAM's record register — the bits an
  algorithm actually reads (`PPMStmt.record`).  ⚠ Without this conjunct the simulation says the
  encoded program keeps the same stabilizer and the same PPM outcome trace while saying NOTHING
  about what it computes: an encoding that exported the wrong slot into `c[0]` would satisfy the
  old three fields exactly. -/
  recs   : est.recs = lst.recs

/-! ## §4. ★★★ THE STEP AND THE RUN. -/

/-- **★★★ ONE STATEMENT.**  Every measuring form reduces to `square_branch`; every other form
leaves the stabilizer and the trace alone. -/
theorem step_encodes {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k) (hc : Compat c B)
    (s t : PPMStmt) (h : EncStmt k c B s t) (o : Bool) (est lst : ExecState)
    (hR : Rel c B k est lst) :
    Rel c B k (stepStmt c.n o est t) (stepStmt k o lst s) := by
  induction h with
  | measure d P Q hQ =>
      refine ⟨?_, ?_, ?_, by simp only [stepStmt]; exact hR.recs⟩
      · simp only [stepStmt, hR.outs]
      · simp only [stepStmt]
        rw [hQ]
        exact square_branch hw hc est.stab lst.stab (P.toDense k) hR.stab hR.widths
          (PauliProduct.toDense_length k P) o
      · simp only [stepStmt]
        exact widths_step lst.stab (P.toDense k) k hR.widths (PauliProduct.toDense_length k P) o
  | measureSel sel d Pt Pe Qt Qe ht he =>
      refine ⟨?_, ?_, ?_, by simp only [stepStmt]; exact hR.recs⟩
      · simp only [stepStmt, hR.outs]
      · simp only [stepStmt, hR.outs]
        by_cases hp : xorParity lst.outs sel = true
        · simp only [hp, if_true]
          rw [ht]
          exact square_branch hw hc est.stab lst.stab (Pt.toDense k) hR.stab hR.widths
            (PauliProduct.toDense_length k Pt) o
        · simp only [Bool.not_eq_true] at hp
          simp only [hp, Bool.false_eq_true, if_false]
          rw [he]
          exact square_branch hw hc est.stab lst.stab (Pe.toDense k) hR.stab hR.widths
            (PauliProduct.toDense_length k Pe) o
      · simp only [stepStmt]
        by_cases hp : xorParity lst.outs sel = true
        · simp only [hp, if_true]
          exact widths_step lst.stab (Pt.toDense k) k hR.widths
            (PauliProduct.toDense_length k Pt) o
        · simp only [Bool.not_eq_true] at hp
          simp only [hp, Bool.false_eq_true, if_false]
          exact widths_step lst.stab (Pe.toDense k) k hR.widths
            (PauliProduct.toDense_length k Pe) o
  | measureSel2 s1 s2 d P00 P01 P10 P11 Q00 Q01 Q10 Q11 h00 h01 h10 h11 =>
      refine ⟨?_, ?_, ?_, by simp only [stepStmt]; exact hR.recs⟩
      · simp only [stepStmt, hR.outs]
      · simp only [stepStmt, hR.outs]
        by_cases hp1 : xorParity lst.outs s1 = true
        · by_cases hp2 : xorParity lst.outs s2 = true
          · simp only [hp1, hp2, if_true]
            rw [h11]
            exact square_branch hw hc est.stab lst.stab (P11.toDense k) hR.stab hR.widths
              (PauliProduct.toDense_length k P11) o
          · simp only [Bool.not_eq_true] at hp2
            simp only [hp1, hp2, if_true, Bool.false_eq_true, if_false]
            rw [h10]
            exact square_branch hw hc est.stab lst.stab (P10.toDense k) hR.stab hR.widths
              (PauliProduct.toDense_length k P10) o
        · simp only [Bool.not_eq_true] at hp1
          by_cases hp2 : xorParity lst.outs s2 = true
          · simp only [hp1, hp2, if_true, Bool.false_eq_true, if_false]
            rw [h01]
            exact square_branch hw hc est.stab lst.stab (P01.toDense k) hR.stab hR.widths
              (PauliProduct.toDense_length k P01) o
          · simp only [Bool.not_eq_true] at hp2
            simp only [hp1, hp2, Bool.false_eq_true, if_false]
            rw [h00]
            exact square_branch hw hc est.stab lst.stab (P00.toDense k) hR.stab hR.widths
              (PauliProduct.toDense_length k P00) o
      · simp only [stepStmt]
        by_cases hp1 : xorParity lst.outs s1 = true
        · by_cases hp2 : xorParity lst.outs s2 = true
          · simp only [hp1, hp2, if_true]
            exact widths_step lst.stab (P11.toDense k) k hR.widths
              (PauliProduct.toDense_length k P11) o
          · simp only [Bool.not_eq_true] at hp2
            simp only [hp1, hp2, if_true, Bool.false_eq_true, if_false]
            exact widths_step lst.stab (P10.toDense k) k hR.widths
              (PauliProduct.toDense_length k P10) o
        · simp only [Bool.not_eq_true] at hp1
          by_cases hp2 : xorParity lst.outs s2 = true
          · simp only [hp1, hp2, if_true, Bool.false_eq_true, if_false]
            exact widths_step lst.stab (P01.toDense k) k hR.widths
              (PauliProduct.toDense_length k P01) o
          · simp only [Bool.not_eq_true] at hp2
            simp only [hp1, hp2, Bool.false_eq_true, if_false]
            exact widths_step lst.stab (P00.toDense k) k hR.widths
              (PauliProduct.toDense_length k P00) o
  | frame P Q => exact ⟨hR.outs, hR.stab, hR.widths, hR.recs⟩
  | correct par a b a' b' =>
      refine ⟨?_, ?_, ?_, by simp only [stepStmt]; split <;> split <;> exact hR.recs⟩
      · simp only [stepStmt, hR.outs]
        split <;> rfl
      · simp only [stepStmt, hR.outs]
        split <;> exact hR.stab
      · simp only [stepStmt]
        split <;> exact hR.widths
  | correctQ mons a b a' b' =>
      refine ⟨?_, ?_, ?_, by simp only [stepStmt]; split <;> split <;> exact hR.recs⟩
      · simp only [stepStmt, hR.outs]
        split <;> rfl
      · simp only [stepStmt, hR.outs]
        split <;> exact hR.stab
      · simp only [stepStmt]
        split <;> exact hR.widths
  | useT q q' => exact ⟨hR.outs, hR.stab, hR.widths, hR.recs⟩
  | useCCZ a b d a' b' d' => exact ⟨hR.outs, hR.stab, hR.widths, hR.recs⟩
  -- ★ THE RECORD CASE.  It exports `est.outs[s]` on one side and `lst.outs[s]` on the other, so
  -- the answers agree exactly BECAUSE the PPM outcome traces already do (`hR.outs`).  This is the
  -- step where `Rel.recs` earns its place: it is not preserved trivially, it is preserved because
  -- the encoding kept the slot numbering.
  | record d s =>
      exact ⟨hR.outs, hR.stab, hR.widths, by simp only [stepStmt, hR.outs, hR.recs]⟩

/-- **★★★ THE WHOLE PROGRAM.**  Induction on the compilation relation. -/
theorem run_encodes {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k) (hc : Compat c B)
    (ω : Nat → Bool) :
    ∀ (p q : PPMProg), EncProg k c B p q → ∀ est lst : ExecState, Rel c B k est lst →
      Rel c B k (run c.n ω est q) (run k ω lst p)
  | [], [], _, _, _, hR => hR
  | s :: p, t :: q, h, est, lst, hR => by
      obtain ⟨hst, hpq⟩ := List.forall₂_cons.mp h
      have ho : est.outs.length = lst.outs.length := by rw [hR.outs]
      have hstep := step_encodes hw hc s t hst (ω lst.outs.length) est lst hR
      show Rel c B k (run c.n ω (stepStmt c.n (ω est.outs.length) est t) q)
                     (run k ω (stepStmt k (ω lst.outs.length) lst s) p)
      rw [ho]
      exact run_encodes hw hc ω p q hpq _ _ hstep

/-! ## §5. ★ THE COMPILATION RELATION IS INHABITED, AND IS NOT THE IDENTITY.

A relational hypothesis that nothing satisfies proves nothing; a relational hypothesis that
everything satisfies proves nothing either.  Both are ruled out here. -/

open FormalRV.QEC.Codes.LP.Basis

/-- The `lp15` encoding basis. -/
def B15 : EncBasis := ⟨lp15LX, lp15LZ⟩

/-- The logical statement: measure `Z̄₀` on a 3-qubit logical register, binding slot 0. -/
def srcStmt : PPMStmt := .measure 0 [⟨0, PKind.z⟩]

/-- Its compiled image: the same measurement on the 15-qubit physical register, along the encoded
axis.  `lp15LZ`'s row 0 is supported on physical qubits 2 and 6. -/
def tgtStmt : PPMStmt := .measure 0 [⟨2, PKind.z⟩, ⟨6, PKind.z⟩]

/-- **★ THE WITNESS.**  The compiled statement really does measure the encoded operator. -/
theorem enc_witness : EncStmt 3 lp15 B15 srcStmt tgtStmt :=
  EncStmt.measure 0 [⟨0, PKind.z⟩] [⟨2, PKind.z⟩, ⟨6, PKind.z⟩] (by decide)

/-- ...and a one-statement compiled program. -/
theorem enc_prog_witness : EncProg 3 lp15 B15 [srcStmt] [tgtStmt] :=
  List.Forall₂.cons enc_witness List.Forall₂.nil

/-- **★ AND THE RELATION IS NOT THE IDENTITY.**  The source statement is not its own compiled
image — the encoded axis lives on different qubits.  Without this, `EncProg` could be satisfied
by leaving the program alone and the theorem would say nothing about encoding. -/
theorem enc_witness_is_not_identity : ¬ EncStmt 3 lp15 B15 srcStmt srcStmt := by
  intro h
  cases h with
  | measure d P Q hQ => exact absurd hQ (by decide)

/-! ## §6. THE GATE. -/

#verify_clean encPauli_ops_eq
#verify_clean map_encPauli_ops
#verify_clean encState_ops_congr
#verify_clean square_branch
#verify_clean widths_step
#verify_clean step_encodes
#verify_clean run_encodes
#verify_clean enc_witness
#verify_clean enc_prog_witness
#verify_clean enc_witness_is_not_identity

end FormalRV.QEC.Semantics.ProgSim
