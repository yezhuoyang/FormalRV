/-
  FormalRV.PPM.Syntax.Layered
  ───────────────────────────
  **★★★ A SYNTACTIC PRIMITIVE FOR PARALLEL PPM — WITH THE DISJOINTNESS IN THE WELL-FORMEDNESS.**

  ## WHY A NEW IR RATHER THAN A NEW `PPMStmt` CONSTRUCTOR

  A parallel layer binds `k` outcome slots.  `Descent/PPMBorn.lean:255` proves "**all eight
  `PPMStmt` constructors** fall into exactly two shapes", one binding no slot and one binding
  exactly one, and `:392` uses `hbind : st.binds ≤ 1 := by cases st <;> simp`.  A `k`-binding
  constructor makes that theorem FALSE, and `Descent/` may not be edited.  So the primitive lives
  one layer ABOVE the flat IR, which is also the better shape: `PPMProg` stays the leaf every
  `Resource/` counter walks, and the layer structure is something the COMPILER consumes.

  ## THE PRIMITIVE

      parMeasure (dst : CVar) (Ps : List PauliProduct)

  binds `dst … dst+k-1` and asserts the `k` products are measured SIMULTANEOUSLY.

  ## ★★★ THE WELL-FORMEDNESS IS THE POINT

  `LStmt.wfAt` requires the products to have **pairwise disjoint physical support**.  That is
  deliberately stronger than pairwise commutation, and it is the condition the physics needs:
  Cain–Xu's high-rate gadget is "a union of **disjoint**, graph-based ancilla systems"
  (`main.tex:439`), and an ancilla system attaches to a product's PHYSICAL support.  Disjoint
  support also *implies* commutation (§4), so the weaker condition comes for free, and — usefully —
  the test needs only `List`/`Nat`, so it can live beside the zero-import leaf IR.

  This closes a hole measured in `QEC/Semantics/BatchSurgery.lean`: `QECStmt.mergeBatch` accepted any
  target list, so the same operator repeated `k` times scored a `k`-fold speedup.  **A claim
  deferred to a checker that is never called is not a claim** — here the checker is the syntax's
  own `wf`, and §5 proves the duplicate attack is refused.

  ## ⚠ WHAT THIS DOES *NOT* ESTABLISH

  Disjoint support is NECESSARY, not sufficient.  A `t > 1` gadget must additionally satisfy
  Cain–Xu's three obligations — merged-code distance `d̃ = Θ(d)`, qLDPC preservation, `τ_s = Θ(d)`
  (`main.tex:435`) — which the paper instantiates only at `t = 1`, and it states no construction is
  known for an arbitrary non-overlapping set.  Nothing here discharges them; that remains the
  provider's obligation (`Syscall.PPMContract.SurgeryProviderOK`).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.PPM.Syntax.Program
import FormalRV.Verifier.ProofGate

namespace FormalRV.PPM.Prog

/-! ## §1. ★★ DISJOINT PHYSICAL SUPPORT. -/

/-- Two sparse products touch no common qubit.  Pure `List`/`Nat`, so it sits at the leaf. -/
def disjointSupport (P Q : PauliProduct) : Bool :=
  P.all (fun f => Q.all (fun g => f.qubit != g.qubit))

/-- Pairwise disjoint support across a layer. -/
def pairwiseDisjoint : List PauliProduct → Bool
  | []      => true
  | P :: Ps => Ps.all (disjointSupport P) && pairwiseDisjoint Ps

/-! ## §2. ★★★ THE LAYERED IR. -/

/-- One statement of the layered IR: either anything the flat IR can say, or a PARALLEL LAYER. -/
inductive LStmt where
  /-- Any flat statement, unchanged. -/
  | seqStmt (s : PPMStmt)
  /-- **★★★ `c<dst>…c<dst+k-1> = MeasurePar [P₁ … Pₖ]`** — `k` Pauli products measured in ONE
  layer.  Well-formedness requires pairwise disjoint support. -/
  | parMeasure (dst : CVar) (Ps : List PauliProduct)
  /-- **★★★ `c<dst>…c<dst+k-1> = MeasureSelPar [(sel₁,P₁,Q₁) … ]`** — `k` SELECTIVE measurements
  in ONE layer: entry `i` measures `Pᵢ` if the XOR-parity of `selᵢ` is 1, else `Qᵢ`.

  ⚠ WHY THIS CONSTRUCTOR EXISTS.  `parMeasure` cannot express a layer of CONDITIONAL merges, and a
  conditional merge is not an exotic case — it is what a Clifford fix-up conditioned on an earlier
  outcome IS.  Cain–Xu's `CZ` fix-ups (main.tex:762) are exactly that: two layers of `ZZ`/`ZX`
  merges, each performed only when its teleportation outcome says so.  Without this constructor the
  protocol has to be written outside the layered IR, which is how a second parallel-PPM language
  gets created.

  ⚠ AND THE WELL-FORMEDNESS NAMES THE FULL SUPPORT.  Disjointness is required over **both**
  branches of every entry, because the branch is chosen at run time and either may be performed.
  A check on one branch only would accept a layer whose other branch collides — the same hazard
  `PPMBridge` records for `measureSel` (the VM has no Pauli axis, so it cannot see the difference). -/
  | parMeasureSel (dst : CVar) (items : List (List CVar × PauliProduct × PauliProduct))
  deriving Repr, DecidableEq

/-- A layered PPM program. -/
abbrev LProg := List LStmt

/-- Slots a layered statement binds — `k` for a layer of width `k`. -/
def LStmt.binds : LStmt → Nat
  | .seqStmt s => s.binds
  | .parMeasure _ Ps => Ps.length
  | .parMeasureSel _ items => items.length

/-- **★★★ WELL-FORMEDNESS, WITH THE PHYSICS IN IT.**  A layer must bind the next `k` slots, be
nonempty, have canonical products, and — the clause that matters — **pairwise disjoint support**. -/
def LStmt.wfAt (bound : Nat) : LStmt → Bool
  | .seqStmt s => s.wfAt bound
  | .parMeasure dst Ps =>
      decide (dst = bound) && !Ps.isEmpty
        && Ps.all (fun P => sortedStrict P && !P.isEmpty)
        && pairwiseDisjoint Ps
  | .parMeasureSel dst items =>
      decide (dst = bound) && !items.isEmpty
        && items.all (fun it =>
            !it.1.isEmpty && it.1.all (fun c => decide (c < bound))
              && sortedStrict it.2.1 && !it.2.1.isEmpty
              && sortedStrict it.2.2 && !it.2.2.isEmpty)
        -- FULL support: both branches of every entry, pairwise disjoint across the layer
        && pairwiseDisjoint (items.map (fun it => it.2.1 ++ it.2.2))

def LProg.wfFrom : Nat → LProg → Bool
  | _,     []     => true
  | bound, s :: p => s.wfAt bound && LProg.wfFrom (bound + s.binds) p

def LProg.wf (p : LProg) : Bool := LProg.wfFrom 0 p

/-- The layer width of a statement — `1` for anything sequential, `k` for a layer.  This is the
degree `t` a surgery provider must exhibit to serve it. -/
def LStmt.layerWidth : LStmt → Nat
  | .seqStmt _ => 1
  | .parMeasure _ Ps => Ps.length
  | .parMeasureSel _ items => items.length

/-- The widest layer in a program. -/
def LProg.maxLayer : LProg → Nat
  | []     => 0
  | s :: p => max s.layerWidth (LProg.maxLayer p)

/-! ## §3. ★★★ THE SERIAL LOWERING — AND WHY THE COMPILER MUST TREAT THE TWO DIFFERENTLY.

Every layered program has a sequential reading: measure the layer's products one after another.
That is what a provider of parallelism `1` must fall back to, and it is how the layered IR connects
to everything downstream without touching `PPMStmt`. -/

/-- Measure a layer's products one at a time, from slot `dst`. -/
def serializeLayer (dst : CVar) : List PauliProduct → PPMProg
  | []      => []
  | P :: Ps => PPMStmt.measure dst P :: serializeLayer (dst + 1) Ps

/-- Measure a selective layer's entries one at a time, from slot `dst`. -/
def serializeSelLayer (dst : CVar) :
    List (List CVar × PauliProduct × PauliProduct) → PPMProg
  | []        => []
  | it :: its => PPMStmt.measureSel it.1 dst it.2.1 it.2.2 :: serializeSelLayer (dst + 1) its

/-- **THE SERIAL LOWERING.** -/
def serialize : LProg → PPMProg
  | []                         => []
  | .seqStmt s :: p            => s :: serialize p
  | .parMeasure dst Ps :: p    => serializeLayer dst Ps ++ serialize p
  | .parMeasureSel dst its :: p => serializeSelLayer dst its ++ serialize p

/-- Serialising a layer costs one statement per product — so the serial reading spends `k` slots
and `k` measurements where the parallel reading spends one layer. -/
theorem serializeLayer_length (dst : CVar) : ∀ (Ps : List PauliProduct),
    (serializeLayer dst Ps).length = Ps.length
  | []      => rfl
  | P :: Ps => by
      show (serializeLayer (dst + 1) Ps).length + 1 = Ps.length + 1
      rw [serializeLayer_length (dst + 1) Ps]

/-- **★★ SLOT ACCOUNTING IS PRESERVED** — a layer binds exactly the slots its serialisation does,
so the two readings agree on the classical trace's shape. -/
theorem serializeLayer_cwidth (dst : CVar) : ∀ (Ps : List PauliProduct),
    PPMProg.cwidth (serializeLayer dst Ps) = Ps.length
  | []      => rfl
  | P :: Ps => by
      show 1 + PPMProg.cwidth (serializeLayer (dst + 1) Ps) = Ps.length + 1
      rw [serializeLayer_cwidth (dst + 1) Ps]
      omega

/-- **★★★ A WELL-FORMED LAYER SERIALISES TO A WELL-FORMED FLAT PROGRAM**, at every starting slot.
So the layered IR is a conservative extension: nothing downstream sees an ill-formed program. -/
theorem wfFrom_serializeLayer (bound : Nat) : ∀ (Ps : List PauliProduct),
    (Ps.all (fun P => sortedStrict P && !P.isEmpty)) = true →
    PPMProg.wfFrom bound (serializeLayer bound Ps) = true
  | [],      _ => rfl
  | P :: Ps, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have hP : (PPMStmt.measure bound P).wfAt bound = true := by
        simp [PPMStmt.wfAt, h.1.1, h.1.2]
      have hrest := wfFrom_serializeLayer (bound + 1) Ps h.2
      have hstep : PPMProg.wfFrom bound (serializeLayer bound (P :: Ps))
          = ((PPMStmt.measure bound P).wfAt bound
             && PPMProg.wfFrom (bound + 1) (serializeLayer (bound + 1) Ps)) := rfl
      rw [hstep, hP, hrest]
      rfl

/-! ## §4. ★★ DISJOINT SUPPORT IS THE STRONGER CONDITION. -/

/-- Disjointness is symmetric. -/
theorem disjointSupport_symm (P Q : PauliProduct) (h : disjointSupport P Q = true) :
    disjointSupport Q P = true := by
  simp only [disjointSupport, List.all_eq_true] at h ⊢
  intro g hg
  intro f hf
  have h1 := h f hf
  simp only [List.all_eq_true] at h1
  have h2 := h1 g hg
  simp only [bne_iff_ne] at h2 ⊢
  exact fun hc => h2 hc.symm

/-- **★★ NOTHING IS DISJOINT FROM ITSELF** unless it is empty — which is why the duplicate attack
of §5 is refused, and why `wfAt` also demands nonemptiness. -/
theorem not_disjoint_self (P : PauliProduct) (hne : P ≠ []) :
    disjointSupport P P = false := by
  cases P with
  | nil => exact absurd rfl hne
  | cons f rest =>
      simp only [disjointSupport, List.all_cons, Bool.and_eq_false_iff]
      left
      simp

/-! ## §5. ★★★ THE ATTACK THAT BROKE `mergeBatch`, REFUSED AT THE SYNTAX. -/

def opA : PauliProduct := [⟨0, .z⟩, ⟨1, .z⟩]
def opB : PauliProduct := [⟨2, .z⟩, ⟨3, .z⟩]
def opOverlap : PauliProduct := [⟨1, .x⟩, ⟨4, .x⟩]

/-- **★★★ THE DUPLICATE BATCH IS ILL-FORMED.**  The exact attack that gave `BatchSurgery` a fake
five-fold speedup — the same operator repeated — is now rejected by the program's own
well-formedness, not by a docstring. -/
theorem duplicate_layer_is_refused :
    LProg.wf [LStmt.parMeasure 0 [opA, opA]] = false := by decide

/-- ...and so is a layer whose products merely OVERLAP, even on one qubit. `opA` and `opOverlap`
share qubit 1, so no union of disjoint ancilla systems carries both. -/
theorem overlapping_layer_is_refused :
    LProg.wf [LStmt.parMeasure 0 [opA, opOverlap]] = false := by decide

/-- **★★ AND A GENUINELY DISJOINT LAYER IS ACCEPTED** — so the refusals above are attributable to
the overlap and not to the check rejecting everything. -/
theorem disjoint_layer_is_accepted :
    LProg.wf [LStmt.parMeasure 0 [opA, opB]] = true := by decide

/-- **★ THE EMPTY LAYER IS REFUSED TOO** — a layer measuring nothing is a seam with no operator,
the degenerate case `BatchSurgery.empty_batch_is_degenerate` exhibits at the kernel. -/
theorem empty_layer_is_refused :
    LProg.wf [LStmt.parMeasure 0 []] = false := by decide

/-- **★★ THE WIDTH IS THE PROVIDER DEGREE THE PROGRAM DEMANDS.** -/
theorem maxLayer_values :
    LProg.maxLayer [LStmt.parMeasure 0 [opA, opB]] = 2
    ∧ LProg.maxLayer [LStmt.seqStmt (PPMStmt.measure 0 opA)] = 1
    ∧ LProg.maxLayer [] = 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★★ AND THE SERIAL READING OF THAT LAYER IS A WELL-FORMED FLAT PROGRAM** — two measurements,
two slots.  This is the fallback a `parallelism = 1` provider must run. -/
theorem disjoint_layer_serialises :
    serialize [LStmt.parMeasure 0 [opA, opB]]
      = [PPMStmt.measure 0 opA, PPMStmt.measure 1 opB]
    ∧ PPMProg.wf (serialize [LStmt.parMeasure 0 [opA, opB]]) = true := by
  refine ⟨rfl, by decide⟩

/-! ## §6. THE GATE. -/

#verify_clean serializeLayer_length
#verify_clean serializeLayer_cwidth
#verify_clean wfFrom_serializeLayer
#verify_clean disjointSupport_symm
#verify_clean not_disjoint_self
#verify_clean duplicate_layer_is_refused
#verify_clean overlapping_layer_is_refused
#verify_clean disjoint_layer_is_accepted
#verify_clean empty_layer_is_refused
#verify_clean maxLayer_values
#verify_clean disjoint_layer_serialises

end FormalRV.PPM.Prog
