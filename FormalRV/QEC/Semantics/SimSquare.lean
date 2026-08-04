/-
  FormalRV.QEC.Semantics.SimSquare
  ────────────────────────────────
  **★★★ THE SIMULATION SQUARE: AN ENCODED PPM STEP *IS* THE LOGICAL PPM STEP.**

  This is the commuting square the LP-qLDPC study named as its one remaining residue.  For a CSS
  code `c` with a symplectically paired logical basis `B`, let

      encState log  :=  log.map (encPauli B)  ++  c.toStabilizers

  be the encoded image of a logical stabilizer state.  Then, for every logical Pauli `P`:

      apply_PPM_pos (encState log) (encPauli B P)   ≡   encState (apply_PPM_pos log P)

  — measuring the ENCODED operator on the ENCODED state gives the encoded image of measuring the
  LOGICAL operator on the LOGICAL state.  Three independently-proved facts carry it, and each is
  the δ-pairing wearing a different hat:

  1. `Enc.encPauli_commutes` — the encoding is a symplectic isometry, so the two runs branch the
     same way at every generator (`find_anticommuting` agrees, §2);
  2. `Enc.xStab_commutes_encPauli` / `zStab_commutes_encPauli` — the code's own checks commute
     with every encoded logical, so `GA.apply_PPM_pos_append_right` peels them off untouched;
  3. `Enc.encPauli_mul_ops` — the encoding is additive on `(x|z)` coordinates, so the Gottesman
     `g ↦ g · g_anti` branch commutes with the encoding as well.  This is why the square needs NO
     side condition bounding how many generators the measurement disturbs.

  ## ⚠ SCOPE — READ THIS BEFORE QUOTING THE RESULT

  **(a) Phase-blind.**  The square is an equality of the OPERATOR columns (`.ops`).  It is *not*
  phase-exact, and cannot be: `encPauli` is a projective, not a linear, homomorphism.  `X̄ᵢ · Z̄ᵢ`
  acquires `(−i)^w` with `w = |supp(lxᵢ) ∩ supp(lzᵢ)|`, the actual overlap WEIGHT, while the
  δ-pairing constrains only its PARITY.  Signs of stabilizer generators are measurement outcomes;
  the branch correspondence — which is what decides whether an outcome is random or forced — is
  §4, proved separately and stated for what it is.

  **(b) This square is `logical PPM ⟷ encoded PPM`.**  It does NOT reach the lattice-surgery
  merge.  `QEC/LatticeSurgery/SurgeryReduction.lean` already records that
  `measureChecks (merged_stabilizers_X g) s = apply_PPM_pos s target` is FALSE as a raw equality —
  the merged register is wider than the data register and the two coincide only after an ancilla
  detach that is not formalized anywhere.  That seam is real and survives this module untouched.
  What closed here is the ENCODING seam, which previously had no object at all.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.PauliEncode
import FormalRV.QEC.Semantics.GottesmanAppend
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.Sim

open FormalRV.Framework.LDPC
open FormalRV.Framework.PauliSem
open FormalRV.Framework.PPMOp
open FormalRV.QEC
open FormalRV.QEC.LogicalFinder
open FormalRV.QEC.Codes.LP.Basis
open FormalRV.QEC.Sym
open FormalRV.QEC.Semantics.Enc
open FormalRV.QEC.Semantics.GA

/-! ## §1. Compatibility of a code with an encoding basis, and the encoded state. -/

/-- The code's checks are shaped, and each is orthogonal to the logicals of the opposite type —
i.e. `X̄ ⊆ ker H_Z` and `Z̄ ⊆ ker H_X`.  This is `LogicalBasis.x_in_ker_hz ∧ z_in_ker_hx`. -/
structure Compat (c : CSSCode) (B : EncBasis) : Prop where
  hxlen : ∀ r ∈ c.hx, r.length = c.n
  hzlen : ∀ r ∈ c.hz, r.length = c.n
  xker  : ∀ r ∈ c.hx, ∀ z ∈ B.Z, gf2dot r z = false
  zker  : ∀ r ∈ c.hz, ∀ x ∈ B.X, gf2dot r x = false


/-- Boolean compatibility check. -/
def CompatB (c : CSSCode) (B : EncBasis) : Bool :=
  c.hx.all (fun r => decide (r.length = c.n)) && c.hz.all (fun r => decide (r.length = c.n))
    && c.hx.all (fun r => B.Z.all (fun z => ! gf2dot r z))
    && c.hz.all (fun r => B.X.all (fun x => ! gf2dot r x))

theorem Compat_of_B {c : CSSCode} {B : EncBasis} (h : CompatB c B = true) : Compat c B := by
  simp only [CompatB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun r hr => by simpa using h1 r hr, fun r hr => by simpa using h2 r hr, ?_, ?_⟩
  · intro r hr z hz
    have := h3 r hr
    simp only [List.all_eq_true] at this
    simpa using this z hz
  · intro r hr x hx
    have := h4 r hr
    simp only [List.all_eq_true] at this
    simpa using this x hx

/-- **THE ENCODED STATE.**  Logical generators FIRST, code checks LAST — the order is
load-bearing: `GA.apply_PPM_pos_append_right` peels a commuting SUFFIX, which keeps every
interesting index at offset zero. -/
def encState (c : CSSCode) (B : EncBasis) (log : StabilizerState) : StabilizerState :=
  log.map (encPauli c.n B) ++ c.toStabilizers

/-- **★ THE CHECKS COMMUTE WITH EVERY ENCODED LOGICAL** — the hypothesis of the suffix lemma. -/
theorem toStabilizers_commutes {c : CSSCode} {B : EncBasis} {k : Nat}
    (hw : B.Wf c.n k) (hc : Compat c B) (p : PauliString) :
    ∀ g ∈ c.toStabilizers, g.commutes (encPauli c.n B p) = true := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp h
    exact xStab_commutes_encPauli hw row (hc.hxlen row hrow) (hc.xker row hrow) p
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp h
    exact zStab_commutes_encPauli hw row (hc.hzlen row hrow) (hc.zker row hrow) p

/-! ## §2. ★ THE TWO RUNS BRANCH THE SAME WAY. -/

/-- **★ `find_anticommuting` AGREES ACROSS THE ENCODING.**  Induction on the logical state; the
head's test is transported by `encPauli_commutes` and the tail is the induction hypothesis. -/
theorem find_anticommuting_map_enc {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k)
    (P : PauliString) (hP : P.ops.length = k) :
    ∀ log : StabilizerState, (∀ g ∈ log, g.ops.length = k) →
      find_anticommuting (log.map (encPauli c.n B)) (encPauli c.n B P)
        = find_anticommuting log P
  | [], _ => rfl
  | g :: log', hlen => by
      have hg : g.ops.length = k := hlen g (List.mem_cons_self ..)
      have hrec : List.findIdx? (fun x => !x.commutes (encPauli c.n B P))
            (log'.map (encPauli c.n B))
          = List.findIdx? (fun x => !x.commutes P) log' :=
        find_anticommuting_map_enc hw P hP log'
          (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
      show List.findIdx? _ (encPauli c.n B g :: log'.map (encPauli c.n B))
             = List.findIdx? _ (g :: log')
      rw [List.findIdx?_cons, List.findIdx?_cons, encPauli_commutes hw g P hg hP, hrec]

/-- `zipIdx` commutes with `map` — three lines, rather than hunted for. -/
theorem zipIdx_map (f : PauliString → PauliString) : ∀ (l : StabilizerState) (m : Nat),
    (l.map f).zipIdx m = (l.zipIdx m).map (fun p => (f p.1, p.2))
  | [], _ => rfl
  | a :: as, m => by
      rw [List.map_cons, List.zipIdx_cons, List.zipIdx_cons, List.map_cons,
          zipIdx_map f as (m + 1)]

/-! ## §3. ★★★ THE ENCODED UPDATE IS THE ENCODED IMAGE OF THE LOGICAL UPDATE. -/

/-- **★★★ THE CORE STEP.**  On the logical block alone, the Gottesman update commutes with the
encoding — index by index, branch by branch. -/
theorem step_map_enc {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k)
    (log : StabilizerState) (P : PauliString)
    (hlog : ∀ g ∈ log, g.ops.length = k) (hP : P.ops.length = k) :
    (apply_PPM_pos (log.map (encPauli c.n B)) (encPauli c.n B P)).map (·.ops)
      = ((apply_PPM_pos log P).map (encPauli c.n B)).map (·.ops) := by
  unfold apply_PPM_pos
  rw [find_anticommuting_map_enc hw P hP log hlog]
  cases hf : find_anticommuting log P with
  | none => rfl
  | some i =>
      have hi : i < log.length := find_anticommuting_lt log P i hf
      have hgi : log[i]? = some log[i] := List.getElem?_eq_getElem hi
      have hai : log[i] ∈ log := List.getElem_mem hi
      have hmi : (log.map (encPauli c.n B))[i]? = some (encPauli c.n B log[i]) := by
        rw [List.getElem?_map, hgi]; rfl
      dsimp only
      rw [hmi, hgi]
      dsimp only
      rw [zipIdx_map]
      simp only [List.map_map]
      refine List.map_congr_left ?_
      rintro ⟨g, j⟩ hp
      have hgmem : g ∈ log := List.fst_mem_of_mem_zipIdx hp
      have hgk : g.ops.length = k := hlog g hgmem
      have haik : log[i].ops.length = k := hlog _ hai
      by_cases hji : j = i
      · simp [hji]
      · by_cases hcm : g.commutes P = true
        · simp [hji, hcm, encPauli_commutes hw g P hgk hP]
        · have hcm' : g.commutes P = false := by
            cases h : g.commutes P
            · rfl
            · exact absurd h hcm
          simp only [Function.comp_apply, hji, if_false, decide_eq_true_eq,
                     encPauli_commutes hw g P hgk hP, hcm', if_false]
          exact (encPauli_mul_ops hw g log[i] hgk haik).symm

/-- **★★★ THE SIMULATION SQUARE.**  `encState` is peeled by the suffix lemma; what remains is
`step_map_enc`. -/
theorem sim_square_ops {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k) (hc : Compat c B)
    (log : StabilizerState) (P : PauliString)
    (hlog : ∀ g ∈ log, g.ops.length = k) (hP : P.ops.length = k) :
    (apply_PPM_pos (encState c B log) (encPauli c.n B P)).map (·.ops)
      = (encState c B (apply_PPM_pos log P)).map (·.ops) := by
  unfold encState
  rw [apply_PPM_pos_append_right _ _ _ (toStabilizers_commutes hw hc P),
      List.map_append, List.map_append, step_map_enc hw log P hlog hP]

/-! ## §4. ★ BRANCH CORRESPONDENCE — the measurement is forced on one side iff on the other.

The Gottesman update is deterministic exactly when no generator anticommutes.  Whether the
encoded measurement has a forced outcome is therefore decided by the same search that decides it
logically, and §2 says the two searches return the same answer.  This is the statement that
survives the phase-blindness of §3: it is about WHICH branch is taken, not about the sign the
branch writes. -/

theorem branch_correspondence {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k)
    (hc : Compat c B) (log : StabilizerState) (P : PauliString)
    (hlog : ∀ g ∈ log, g.ops.length = k) (hP : P.ops.length = k) :
    find_anticommuting (encState c B log) (encPauli c.n B P) = find_anticommuting log P := by
  unfold encState
  rw [find_anticommuting_append_right _ _ _ (toStabilizers_commutes hw hc P),
      find_anticommuting_map_enc hw P hP log hlog]

/-- ...and hence the encoded measurement is forced exactly when the logical one is. -/
theorem determinism_correspondence {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k)
    (hc : Compat c B) (log : StabilizerState) (P : PauliString)
    (hlog : ∀ g ∈ log, g.ops.length = k) (hP : P.ops.length = k) :
    (find_anticommuting (encState c B log) (encPauli c.n B P)).isNone
      = (find_anticommuting log P).isNone := by
  rw [branch_correspondence hw hc log P hlog hP]

/-- The disturbance COUNT is preserved too — the encoded measurement destroys exactly as many
generators as the logical one. -/
theorem antiCount_correspondence {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k)
    (hc : Compat c B) (log : StabilizerState) (P : PauliString)
    (hlog : ∀ g ∈ log, g.ops.length = k) (hP : P.ops.length = k) :
    antiCount (encState c B log) (encPauli c.n B P) = antiCount log P := by
  unfold encState
  rw [antiCount_append_right _ _ _ (toStabilizers_commutes hw hc P)]
  unfold antiCount
  rw [List.countP_map]
  refine List.countP_congr ?_
  intro g hg
  rw [Function.comp_apply, encPauli_commutes hw g P (hlog g hg) hP]

/-! ## §5. ★ THE SCHEDULE, NOT JUST THE INSTRUCTION.

A single square is not compositionality.  §5 lifts it along a whole list of measurements, which
is what "a schedule of PPMs" means.  The invariant that makes the induction go through is that
the logical state stays `k`-wide, which is `apply_PPM_pos_widths`. -/

/-- Widths are preserved by the update: the new generators are the measured operator, an old
generator, or a product of two old ones. -/
theorem apply_PPM_pos_widths (log : StabilizerState) (P : PauliString) (k : Nat)
    (hlog : ∀ g ∈ log, g.ops.length = k) (hP : P.ops.length = k) :
    ∀ g ∈ apply_PPM_pos log P, g.ops.length = k := by
  unfold apply_PPM_pos
  cases hf : find_anticommuting log P with
  | none => exact hlog
  | some i =>
      have hi : i < log.length := find_anticommuting_lt log P i hf
      have hgi : log[i]? = some log[i] := List.getElem?_eq_getElem hi
      have hai : log[i] ∈ log := List.getElem_mem hi
      dsimp only
      rw [hgi]
      dsimp only
      intro g hg
      obtain ⟨⟨h, j⟩, hmem, rfl⟩ := List.mem_map.mp hg
      have hhmem : h ∈ log := List.fst_mem_of_mem_zipIdx hmem
      by_cases hji : j = i
      · simp only [hji, decide_true, if_true]; exact hP
      · by_cases hcm : h.commutes P = true
        · simp only [hji, decide_false, if_false, hcm, if_true]
          exact hlog h hhmem
        · have hcm' : h.commutes P = false := by
            cases hx : h.commutes P
            · rfl
            · exact absurd hx hcm
          simp only [hji, decide_false, if_false, hcm', if_false]
          exact FormalRV.Framework.PPMUpdate.mul_length_eq h log[i] k
            (hlog h hhmem) (hlog _ hai)

/-- Run a schedule of PPMs, in order. -/
def runPPM (s : StabilizerState) : List PauliString → StabilizerState
  | [] => s
  | P :: Ps => runPPM (apply_PPM_pos s P) Ps

/-- Two states with equal operator columns stay equal under any schedule — `GA.commutes_ops` and
`PPMUpdate.mul_ops` say the update reads nothing else.  This is what makes a phase-blind square
COMPOSE, and without it §5 would be a single-step result dressed up as a schedule result. -/
theorem runPPM_congr_ops : ∀ (Ps : List PauliString) (s t : StabilizerState),
    s.map (·.ops) = t.map (·.ops) →
    (runPPM s Ps).map (·.ops) = (runPPM t Ps).map (·.ops)
  | [], _, _, h => h
  | P :: Ps, s, t, h => runPPM_congr_ops Ps _ _ (apply_PPM_pos_congr_ops s t P h)

/-- **★★★ THE SCHEDULE SQUARE.**  A whole sequence of encoded PPMs is the encoded image of the
same sequence of logical PPMs.  This is the statement `LPScheduleCompose` §4 said did not
exist. -/
theorem sim_square_schedule {c : CSSCode} {B : EncBasis} {k : Nat} (hw : B.Wf c.n k)
    (hc : Compat c B) :
    ∀ (Ps : List PauliString) (log : StabilizerState),
      (∀ g ∈ log, g.ops.length = k) → (∀ P ∈ Ps, P.ops.length = k) →
      (runPPM (encState c B log) (Ps.map (encPauli c.n B))).map (·.ops)
        = (encState c B (runPPM log Ps)).map (·.ops)
  | [], log, _, _ => rfl
  | P :: Ps, log, hlog, hPs => by
      have hP : P.ops.length = k := hPs P (List.mem_cons_self ..)
      have hstep := sim_square_ops hw hc log P hlog hP
      have hnext : ∀ g ∈ apply_PPM_pos log P, g.ops.length = k :=
        apply_PPM_pos_widths log P k hlog hP
      have hrec := sim_square_schedule hw hc Ps (apply_PPM_pos log P) hnext
        (fun x hx => hPs x (List.mem_cons_of_mem _ hx))
      show (runPPM (apply_PPM_pos (encState c B log) (encPauli c.n B P))
              (Ps.map (encPauli c.n B))).map (·.ops)
             = (encState c B (runPPM (apply_PPM_pos log P) Ps)).map (·.ops)
      rw [← hrec]
      exact runPPM_congr_ops _ _ _ hstep

/-! ## §6. THE GATE. -/

#verify_clean Compat_of_B
#verify_clean toStabilizers_commutes
#verify_clean find_anticommuting_map_enc
#verify_clean zipIdx_map
#verify_clean step_map_enc
#verify_clean sim_square_ops
#verify_clean branch_correspondence
#verify_clean determinism_correspondence
#verify_clean antiCount_correspondence
#verify_clean apply_PPM_pos_widths
#verify_clean runPPM_congr_ops
#verify_clean sim_square_schedule

end FormalRV.QEC.Semantics.Sim
