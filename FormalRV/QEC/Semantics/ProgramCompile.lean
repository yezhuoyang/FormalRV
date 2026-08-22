/-
  FormalRV.QEC.Semantics.ProgramCompile
  ─────────────────────────────────────
  **★★★ THE LOWERING IS A FUNCTION, AND IT IS CORRECT ON EVERY PROGRAM.**

  `ProgramSimulation` states the compilation obligation RELATIONALLY (`EncStmt`, `EncProg`) and
  inhabits it with one hand-checked statement.  That is enough to make `run_encodes` non-vacuous
  and not enough to say "the compiled Shor program": for that the compiler has to be a function,
  applied to a whole program, with its obligation discharged uniformly.

  The one thing standing in the way was a dense→sparse round-trip for `PauliProduct`, which the
  repository did not have.  §1 supplies it:

      (toSparse l).toDense l.length = ⟨plus, l⟩            (`toDense_toSparse`)

  proved through a single indexed lemma about `lookupK` with the offset generalised.  §2 is then
  the compiler, §3 its correctness — every statement form, by induction — and §4 the capstone:

      run c.n ω (encoded state) (compileProg p)  ≡  encoded (run k ω state p)

  for EVERY program `p`, with `compileProg` an actual function.

  ## ⚠ SCOPE

  Unchanged from `SimSquare`: phase-blind, and `logical PPM ⟷ encoded PPM` only.  This module
  removes the "you never built the compiler" objection, not the seam below it.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.ProgramSimulation
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.PC

open FormalRV.Framework.PauliSem
open FormalRV.Framework.PPMOp
open FormalRV.PPM.Prog
open FormalRV.QEC
open FormalRV.QEC.Semantics.Enc
open FormalRV.QEC.Semantics.Sim
open FormalRV.QEC.Semantics.ProgSim

/-! ## §1. ★★ THE DENSE → SPARSE ROUND-TRIP. -/

/-- The sparse kind of a dense letter; `I` is absent from a sparse product. -/
def kindOf : Pauli → Option PKind
  | .I => none
  | .X => some PKind.x
  | .Y => some PKind.y
  | .Z => some PKind.z

/-- Sparsify a letter list whose first position is qubit `m`. -/
def toSparseFrom (m : Nat) : List Pauli → PauliProduct
  | []     => []
  | a :: l =>
      match kindOf a with
      | some k => ⟨m, k⟩ :: toSparseFrom (m + 1) l
      | none   => toSparseFrom (m + 1) l

/-- Sparsify a dense operator. -/
def toSparse (l : List Pauli) : PauliProduct := toSparseFrom 0 l

/-- **THE INDEXED LEMMA.**  Reading position `j` out of the sparsification of `l` placed at offset
`m` gives `l`'s letter at `j - m`, and `none` before the block starts.  Out of range on the right
is `none` too, because `getD` reads `I` there and `kindOf I = none` — so no side condition. -/
theorem lookupK_toSparseFrom : ∀ (l : List Pauli) (m j : Nat),
    PauliProduct.lookupK (toSparseFrom m l) j
      = if j < m then none else kindOf (l.getD (j - m) Pauli.I)
  | [], m, j => by
      show (List.find? _ ([] : PauliProduct)).map _ = _
      by_cases h : j < m <;> simp [h, kindOf]
  | a :: l, m, j => by
      have ih := lookupK_toSparseFrom l (m + 1) j
      by_cases hk : kindOf a = none
      · have hstep : toSparseFrom m (a :: l) = toSparseFrom (m + 1) l := by
          show (match kindOf a with
                | some k => (⟨m, k⟩ : PFactor) :: toSparseFrom (m + 1) l
                | none => toSparseFrom (m + 1) l) = _
          rw [hk]
        rw [hstep, ih]
        by_cases h1 : j < m
        · simp [h1, Nat.lt_succ_of_lt h1]
        · by_cases h2 : j < m + 1
          · have hjm : j = m := by omega
            simp [h1, h2, hjm, hk]
          · have : j - m = (j - (m + 1)) + 1 := by omega
            simp [h1, h2, this]
      · obtain ⟨k, hkv⟩ : ∃ k, kindOf a = some k := by
          cases hka : kindOf a with
          | none => exact absurd hka hk
          | some k => exact ⟨k, rfl⟩
        have hstep : toSparseFrom m (a :: l) = ⟨m, k⟩ :: toSparseFrom (m + 1) l := by
          show (match kindOf a with
                | some k' => (⟨m, k'⟩ : PFactor) :: toSparseFrom (m + 1) l
                | none => toSparseFrom (m + 1) l) = _
          rw [hkv]
        rw [hstep]
        show (List.find? (fun f => f.qubit == j) (⟨m, k⟩ :: toSparseFrom (m + 1) l)).map _ = _
        rw [List.find?_cons]
        by_cases hjm : m = j
        · subst hjm
          simp only [beq_self_eq_true]
          have : ¬ (m < m) := by omega
          simp [this, hkv]
        · have hb : ((⟨m, k⟩ : PFactor).qubit == j) = false := by simpa using hjm
          rw [hb]
          show PauliProduct.lookupK (toSparseFrom (m + 1) l) j = _
          rw [ih]
          by_cases h1 : j < m
          · simp [h1, Nat.lt_succ_of_lt h1]
          · have h2 : ¬ (j < m + 1) := by omega
            have : j - m = (j - (m + 1)) + 1 := by omega
            simp [h1, h2, this]

/-- Reading a list back through `range` of its own length is the identity. -/
theorem map_getD_range (l : List Pauli) :
    (List.range l.length).map (fun i => l.getD i Pauli.I) = l := by
  apply List.ext_getElem
  · simp
  · intro n _ h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Rebuilding a letter from its sparse kind is the identity. -/
theorem dense_kindOf (a : Pauli) :
    (match kindOf a with | some k => k.toPauli | none => Pauli.I) = a := by
  cases a <;> rfl

/-- **★★ THE ROUND-TRIP.**  Sparsify then densify at the operator's own width and nothing moves.
This is what makes a compiled `PPMStmt` able to name an encoded operator. -/
theorem toDense_toSparse (l : List Pauli) :
    (toSparse l).toDense l.length = ⟨Phase.plus, l⟩ := by
  show (⟨Phase.plus, (List.range l.length).map (fun i =>
      match PauliProduct.lookupK (toSparse l) i with
      | some k => k.toPauli | none => Pauli.I)⟩ : PauliString) = _
  refine congrArg (fun ops => (⟨Phase.plus, ops⟩ : PauliString)) ?_
  refine Eq.trans (List.map_congr_left ?_) (map_getD_range l)
  intro i _
  show (match PauliProduct.lookupK (toSparseFrom 0 l) i with
        | some k => k.toPauli | none => Pauli.I) = _
  rw [lookupK_toSparseFrom l 0 i]
  simp only [Nat.not_lt_zero, if_false, Nat.sub_zero]
  exact dense_kindOf _

/-- Rebuilding a `+`-phase string from its own ops is the identity. -/
theorem eta_plus (X : PauliString) (h : X.phase = Phase.plus) :
    (⟨Phase.plus, X.ops⟩ : PauliString) = X := by
  cases X with
  | mk ph ops => simp_all

/-! ## §2. ★ THE COMPILER. -/

/-- The encoded image of a source product, as a sparse product on the physical register. -/
def compileProduct (n : Nat) (B : EncBasis) (k : Nat) (P : PauliProduct) : PauliProduct :=
  toSparse (encPauli n B (P.toDense k)).ops

/-- **★ THE COMPILER.**  Measurement axes are replaced by their encoded images; everything else
passes through, because nothing else touches the stabilizer. -/
def compileStmt (n : Nat) (B : EncBasis) (k : Nat) : PPMStmt → PPMStmt
  | .measure d P => .measure d (compileProduct n B k P)
  | .measureSel sel d Pt Pe =>
      .measureSel sel d (compileProduct n B k Pt) (compileProduct n B k Pe)
  | .measureSel2 s1 s2 d P00 P01 P10 P11 =>
      .measureSel2 s1 s2 d (compileProduct n B k P00) (compileProduct n B k P01)
        (compileProduct n B k P10) (compileProduct n B k P11)
  | .frame P => .frame P
  | .correct par a b => .correct par a b
  | .correctQ mons a b => .correctQ mons a b
  -- ★ A RECORD IS NOT RE-INDEXED BY ENCODING.  It names a PPM slot and a program record, and
  -- encoding changes neither numbering — only measurement AXES move to the physical register.
  | .record d s => .record d s
  | .useT q => .useT q
  | .useCCZ a b c => .useCCZ a b c

/-- The compiler on a whole program. -/
def compileProg (n : Nat) (B : EncBasis) (k : Nat) (p : PPMProg) : PPMProg :=
  p.map (compileStmt n B k)

/-! ## §3. ★★★ CORRECTNESS OF THE COMPILER. -/

/-- **★★ EVERY COMPILED PRODUCT MEASURES THE ENCODED OPERATOR.**  The round-trip lands exactly:
`toDense` writes phase `plus`, and `encPauli` carries the source phase, which is also `plus`. -/
theorem compileProduct_correct {B : EncBasis} {n k : Nat} (hw : B.Wf n k) (P : PauliProduct) :
    (compileProduct n B k P).toDense n = encPauli n B (P.toDense k) := by
  have hlen : (encPauli n B (P.toDense k)).ops.length = n := encPauli_length hw _
  have h := toDense_toSparse (encPauli n B (P.toDense k)).ops
  rw [hlen] at h
  rw [compileProduct, h]
  exact eta_plus _ rfl

/-- **★★★ THE COMPILER SATISFIES THE COMPILATION RELATION, ON EVERY STATEMENT.** -/
theorem compileStmt_correct {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k)
    (s : PPMStmt) : EncStmt k c B s (compileStmt c.n B k s) := by
  cases s with
  | measure d P => exact EncStmt.measure d P _ (compileProduct_correct hw P)
  | measureSel sel d Pt Pe =>
      exact EncStmt.measureSel sel d Pt Pe _ _
        (compileProduct_correct hw Pt) (compileProduct_correct hw Pe)
  | measureSel2 s1 s2 d P00 P01 P10 P11 =>
      exact EncStmt.measureSel2 s1 s2 d P00 P01 P10 P11 _ _ _ _
        (compileProduct_correct hw P00) (compileProduct_correct hw P01)
        (compileProduct_correct hw P10) (compileProduct_correct hw P11)
  | frame P => exact EncStmt.frame P P
  | correct par a b => exact EncStmt.correct par a b a b
  | correctQ mons a b => exact EncStmt.correctQ mons a b a b
  | useT q => exact EncStmt.useT q q
  | useCCZ a b d => exact EncStmt.useCCZ a b d a b d
  -- ★ the record compiles to itself, indices and all — see `EncStmt.record`.
  | record d s => exact EncStmt.record d s

/-- **★★★ ...AND ON EVERY PROGRAM.** -/
theorem compileProg_correct {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k) :
    ∀ p : PPMProg, EncProg k c B p (compileProg c.n B k p)
  | [] => List.Forall₂.nil
  | s :: p => List.Forall₂.cons (compileStmt_correct hw s) (compileProg_correct hw p)

/-! ## §4. ★★★ THE CAPSTONE. -/

/-- **★★★ THE COMPILED PROGRAM'S ENCODED RUN IS THE ENCODED LOGICAL RUN — FOR EVERY PROGRAM.**
No relation to inhabit, no witness to check: `compileProg` is a function and this holds at every
program, every outcome stream and every starting logical state. -/
theorem compiled_run_encodes {c : CSSCode} {B : EncBasis} {k : Nat}
    (hw : B.Wf c.n k) (hc : Compat c B) (ω : Nat → Bool) (p : PPMProg)
    (log : StabilizerState) (hlog : ∀ g ∈ log, g.ops.length = k) :
    Rel c B k
      (run c.n ω (ExecState.init (encState c B log)) (compileProg c.n B k p))
      (run k ω (ExecState.init log) p) :=
  run_encodes hw hc ω p _ (compileProg_correct hw p) _ _ ⟨rfl, rfl, hlog, rfl⟩

/-! ## §5. ★ NON-VACUITY: the compiler is not the identity. -/

open FormalRV.QEC.Codes.LP.Basis in
/-- A source statement measuring `Z̄₀` on three logical qubits. -/
def srcM : PPMStmt := .measure 0 [⟨0, PKind.z⟩]

/-- **★ THE COMPILER MOVES THE OPERATOR.**  `Z̄₀`'s encoded image is supported on physical qubits
2 and 6, not on qubit 0 — so `compileStmt` is not a dressed-up identity. -/
theorem compiler_is_not_identity :
    compileStmt 15 ProgSim.B15 3 srcM ≠ srcM := by decide

/-- ...and it computes exactly the hand-checked witness `ProgramSimulation` §5 exhibited, which is
the consistency check between the function and the relation. -/
theorem compiler_matches_witness :
    compileStmt 15 ProgSim.B15 3 ProgSim.srcStmt = ProgSim.tgtStmt := by decide

/-- **★ AND IT LEAVES THE NON-MEASURING FORMS ALONE**, which is what makes the classical trace
line up in `run_encodes`. -/
theorem compiler_fixes_classical :
    compileStmt 15 ProgSim.B15 3 (.useT 4) = .useT 4
    ∧ compileStmt 15 ProgSim.B15 3 (.correct [0] [] []) = .correct [0] [] [] := by
  refine ⟨rfl, rfl⟩

/-! ## §6. THE GATE. -/

#verify_clean lookupK_toSparseFrom
#verify_clean map_getD_range
#verify_clean dense_kindOf
#verify_clean toDense_toSparse
#verify_clean eta_plus
#verify_clean compileProduct_correct
#verify_clean compileStmt_correct
#verify_clean compileProg_correct
#verify_clean compiled_run_encodes
#verify_clean compiler_is_not_identity
#verify_clean compiler_matches_witness
#verify_clean compiler_fixes_classical

end FormalRV.QEC.Semantics.PC
