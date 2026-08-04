/-
  FormalRV.Shor.CFS.CoherentDlogResidueVec -- GAP-2 Milestone 5b for the Gidney 2025 (2505.15917)
  CFS formalization: FOLD the closed one-prime dlog oracle (`coherentDlogResidue`, M4.5) over `numP`
  primes -- the dlog-method analogue of `coherentResidueVec` (the RNS residue vector).

  ## What this file is (mirrors `CoherentResidueVecCorrect.lean` EXACTLY, block gate = M4.5 dlog weld)

  `coherentResidueVec` assembles the per-prime `coherentResidueSeq` (residue engine reading `|e>` at a
  PARAMETER `eBase`) over `j < numP` via `shiftGate (residueBlockBase j)`, with ONE SHARED `|e>` above
  all blocks -- because `coherentResidueSeq`'s `|e>`-read is parametric, block `j` points its read at
  RELATIVE `(numP-j)*residueWidth` and, after the block shift, lands at the SAME absolute shared base.

  Here the per-block gate is the M4.5 dlog weld `coherentDlogResidue` (`CoherentDlogResidue.lean:496`),
  which reads `|e>` NOT at a parameter but via `dlogLoop1`'s INPUT encoding
  `mulInputOf cuccaroAdder w1 Md numWin_dlog e` at wires `[1+2*w1+span(Md), dlogFootprint)` INSIDE its
  own block.  So `coherentDlogResidue`'s `|e>`-read is BLOCK-LOCAL, not a free `eBase`.

  ## The shared-|e> layout challenge (surfaced HONESTLY -- see `shared_e_mechanism` in the schema)

  Because `coherentDlogResidue` reads `|e>` from its own low input wires, `shiftGate (blockBase j)`
  places block `j`'s `|e>` at `blockBase j + (1+2*w1+span(Md))` -- a DIFFERENT absolute position for
  each `j`.  The `coherentResidueVec` relative-position trick (which relies on a parametric `eBase`)
  therefore does NOT transfer verbatim: there is no free `eBase` to aim at a shared high base.

  This file DELIVERS the real fold and CLOSES three of the four deliverables UNCONDITIONALLY, per block
  reading its OWN `mulInputOf`-encoded `|e>` (each block's input region seeded from the SAME `e`):

    * (1) `coherentDlogResidueVec` -- the REAL `Gate.seq` fold, block `j` = `shiftGate (blockBase j)
      (coherentDlogResidue with (gp j, pj, D j))`, spaced by the per-block width `dlogResidueWidth`.
    * (2) PER-BLOCK VALUE `coherentDlogResidueVec_block_value` -- block `j`'s residue register decodes
      to `modexpProd g N (numWin_dlog*w1) e % pj` (the per-prime PSEUDO-residue), REUSING
      `coherentDlogResidue_value` per block + the disjoint-placement framing.
    * (2-disj) DISJOINTNESS, PROVEN (Avoids/frame, NOT assumed):
        - `coherentDlogResidue_fixes_above` -- one block fixes every wire >= its own footprint (the
          four constituent frames composed: dlogLoop1 / route / init / shifted residue engine).
        - `shiftGate_frame` -- a shifted block fixes every wire below its base.
      Together: block `j` disturbs neither lower blocks (`shiftGate_frame`) nor higher blocks / the
      SHARED `|e>` register above all of them (`fixes_above`).
    * (3) T-COUNT `tcount_coherentDlogResidueVec` -- the fold-SUM of the per-block
      `coherentDlogResidue` T-counts on the SAME object (via `tcount_foldl_seq_sum`), symbolic,
      len(UNREDUCED S) wording preserved (each block is `Md = len(unreduced S)` exponent bits wide).

  ## The shared-|e> routing crux -- DISCHARGED (GAP-2 Milestone 5b, Section 6)

  Making all blocks read ONE physical `|e>` register (instead of per-block copies) requires ROUTING the
  shared `|e>` into each block's `dlogLoop1` input region.  Section 6 DISCHARGES this with a CONCRETE
  T-free CNOT/`X` `|e>`-fanout `loadSharedEBlock` (reads the shared `|e>` at RELATIVE
  `(numP-j)*dlogResidueWidth`, so post-shift at the SAME absolute `sharedEBase`, and produces at the
  block's input region EXACTLY `mulInputOf cuccaroAdder w1 Md numWin_dlog e`).  The old open
  obligation `DlogResidueVecSharedERouting` is now the PROVEN lemma
  `dlogResidueVecSharedERouting_holds` (the concrete loader witnesses the `Exists`).  The composed
  physically-shared oracle `dlogResidueVecShared := dlogEFanout ; coherentDlogResidueVec ;
  dlogEUnfanout` is FULLY REVERSIBLE: (a) `dlogResidueVecShared_block_value` -- each block decodes to
  its per-prime pseudo-residue; (b) `dlogResidueVecShared_e_preserved` -- the shared `|e>` is
  preserved; (c) `dlogResidueVecShared_copies_clean` -- every per-block `|e>`-copy AND ctrl bit is
  cleared to 0.  The composed-oracle value theorem carries NO routing hypothesis.

  This file is ASCII-only (no Unicode anywhere, including comments).  No sorry/admit/axiom/native_decide.
-/
import FormalRV.Shor.CFS.CoherentDlogResidue
import FormalRV.Shor.CFS.CoherentResidueVecCorrect

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate_at shiftGate_frame tcount_shiftGate)

/-! ## Section 1. The per-block footprint of one dlog weld, and the "fixes above" frame.

  `coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv` is
  `dlogLoop1 ; routeAccToExp(to dlogFootprint+eBase) ; initResidueBlock(at dlogFootprint) ;
   shiftGate dlogFootprint (coherentResidueSeq ... eBase anc ...)`.

  Its highest touched wire is the residue engine's shared ancilla, at absolute `dlogFootprint + anc`.
  So `dlogResidueFootprint := dlogFootprint + anc + 1` is the first wire STRICTLY ABOVE the whole
  weld.  With `anc = eBase + Md` (the M4.5 layout), this is `dlogFootprint + eBase + Md + 1`. -/

/-- **The per-block footprint** of one dlog residue weld: the first wire strictly above everything the
    weld touches (the residue engine's ancilla `dlogFootprint + anc` inclusive). -/
def dlogResidueFootprint (w1 Md numWin_dlog anc : Nat) : Nat :=
  dlogFootprint w1 Md numWin_dlog + anc + 1

/-- **The residue engine `coherentResidueSeq` avoids every wire STRICTLY ABOVE its ancilla**
    (`anc < q`), UNCONDITIONALLY (no ancilla-cleanliness).  The `M`-step fold only touches its
    footprint `[0, footprint)`, the flags `eBase + k` for `k < M` (all `<= eBase + M`), and the
    ancilla `anc`; with `eBase + M <= anc < q`, all of those are `< q`, so `q` is avoided.  A
    BOUNDED-flag companion of `coherentResidueSeq_avoids` (which over-quantifies `hqflag` to ALL `k`
    and thus cannot see `q > eBase + M`).  Inducts on the fold length via `coherentMulStep_avoids`. -/
theorem coherentResidueSeq_avoids_above_anc (w bits pj numWin g N M eBase anc q : Nat)
    (ainv : Nat -> Nat) (hw : 0 < w) (hbits : numWin * w = bits)
    (hqfoot : modNMulFootprint w bits numWin <= q) (heaM : eBase + M <= anc) (hqa : anc < q) :
    Avoids q (coherentResidueSeq w bits pj numWin g N M eBase anc ainv) := by
  show Avoids q (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv M)
  suffices h : forall n, n <= M ->
      Avoids q (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n) from h M (le_refl _)
  intro n
  induction n with
  | zero => intro _; exact trivial
  | succ n ih =>
      intro hn
      have hnM : n < M := by omega
      have hsplit : coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv (n + 1)
          = Gate.seq (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
              (coherentMulStep w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc) := by
        unfold coherentResidueSeqUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsplit]
      exact And.intro (ih (by omega))
        (coherentMulStep_avoids w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc q hw
          hbits hqfoot (by omega) (by omega))

/-- **One dlog weld FIXES every wire STRICTLY ABOVE its footprint's ancilla**, i.e. every
    `q > dlogFootprint + anc`.  UNCONDITIONAL (no input-cleanliness): every constituent gate avoids
    such a wire.  dlogLoop1 (`dlogLoop1_fixes_above`, `q >= dlogFootprint`), the adapter
    (`routeAccToExp_outside`: acc slots `< dlogFootprint`, shifted-exp slots `< dlogFootprint+eBase+Md
    <= dlogFootprint+anc < q`), the init gate (two `X` at `dlogFootprint+{ctrl, yBase}`, both
    `< dlogFootprint+anc`), and the shifted residue engine (`applyNat_shiftGate_at` down-shifts to
    `q-dlogFootprint > anc`, which `coherentResidueSeq_avoids` handles: above footprint, `!= anc`,
    `!= eBase+k` since all flags `<= eBase+Md <= anc`).  PROVEN via `Avoids`/`applyNat_avoids`, not
    assumed -- the disjointness the SHARED `|e>` register above all blocks needs. -/
theorem coherentDlogResidue_fixes_above (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (f : Nat -> Bool) (q : Nat) (hq : dlogFootprint w1 Md numWin_dlog + anc < q) :
    Gate.applyNat (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv) f q
      = f q := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  -- Peel the outer seq structure of the weld.
  show Gate.applyNat
      (shiftGate dfp (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv))
      (Gate.applyNat (initResidueBlock w bits dfp)
        (Gate.applyNat (routeAccToExp w1 Md (dfp + eBase))
          (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog) f))) q = f q
  -- (a) the shifted residue engine avoids q: down-shift to r = q - dfp > anc, then Avoids.
  have hqdfp : dfp <= q := by omega
  set r := q - dfp with hrdef
  have hqr : q = r + dfp := by rw [hrdef]; omega
  rw [hqr]
  have hranc : anc < r := by omega
  rw [applyNat_shiftGate_at dfp (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv) _ r,
      applyNat_avoids r (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv) _
        (coherentResidueSeq_avoids_above_anc w bits pj numWin gp pj Md eBase anc r ainv hw hbits
          (by omega) hanc hranc)]
  -- (b) init gate avoids r + dfp (both X at dfp+{ctrl<anc, yBase<anc} < r+dfp).
  have hyfit : 1 + 2 * w + (2 * bits + 1) < modNMulFootprint w bits numWin := by
    unfold modNMulFootprint; omega
  rw [applyNat_avoids (r + dfp) (initResidueBlock w bits dfp) _
      (And.intro
        (by show Ne (r + dfp) (dfp + ulookup_ctrl_idx); unfold ulookup_ctrl_idx; omega)
        (by
          show Ne (r + dfp) (dfp + (1 + 2 * w + (2 * bits + 1)))
          have : (1 : Nat) + 2 * w + (2 * bits + 1) < eBase := by omega
          omega))]
  -- (c) adapter avoids r + dfp (acc slots < dfp; shifted-exp slots = dfp+eBase+k, k<Md, <= dfp+anc < r+dfp).
  rw [routeAccToExp_outside w1 Md (dfp + eBase)
      (fun k hk => augendIdx_lt_shifted_eBase w1 Md numWin_dlog eBase k hk) _ (r + dfp)
      (fun k hk => And.intro
        (by
          show Ne (r + dfp) ((1 + 2 * w1) + 2 * k + 1)
          have : (1 : Nat) + 2 * w1 + 2 * k + 1 < dfp := by rw [hdfp]; unfold dlogFootprint; omega
          omega)
        (by show Ne (r + dfp) ((dfp + eBase) + k); omega))]
  -- (d) dlogLoop1 fixes r + dfp (>= dfp).
  exact dlogLoop1_fixes_above D w1 Md numWin_dlog (r + dfp) hw1 (by omega) f

/-- **One dlog weld AVOIDS every wire `>= dlogResidueFootprint`** (the `Avoids` form of
    `fixes_above`, at the shared canonical `anc = eBase + Md`).  Each constituent gate avoids such a
    wire: dlogLoop1 (`wellTyped_avoids` at `dlogFootprint`), the adapter (`routeAccToExp_Avoids`, all
    acc/shifted-exp slots below), the init gate (two `X` below), and the shifted residue engine
    (`shiftGate_avoids` + `coherentResidueSeqUpto_avoids_bounded`: above footprint, `!= anc`, and off
    the real flags `eBase+k`, `k < Md`).  This is what `applyNat_eq_of_avoids` consumes to make block
    `j`'s residue read INDEPENDENT of the other blocks' data above its footprint. -/
theorem coherentDlogResidue_Avoids_above (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (q : Nat) (hq : dlogResidueFootprint w1 Md numWin_dlog (eBase + Md) <= q) :
    Avoids q (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase (eBase + Md) ainv) := by
  unfold dlogResidueFootprint at hq
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  have hyfit : 1 + 2 * w + (2 * bits + 1) < modNMulFootprint w bits numWin := by
    unfold modNMulFootprint; omega
  -- coherentDlogResidue = ((dlogLoop1 ; route) ; init) ; shiftedResidue.
  have hloop : Avoids q (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog) :=
    wellTyped_avoids dfp q (by omega) _
      (dlogLoop1_wellTyped D w1 Md numWin_dlog dfp hw1 (le_refl _))
  have hroute : Avoids q (routeAccToExp w1 Md (dfp + eBase)) :=
    routeAccToExp_Avoids w1 Md (dfp + eBase) q (fun k hk => And.intro
      (by
        show Ne q ((1 + 2 * w1) + 2 * k + 1)
        have : (1 : Nat) + 2 * w1 + 2 * k + 1 < dfp := by rw [hdfp]; unfold dlogFootprint; omega
        omega)
      (by show Ne q ((dfp + eBase) + k); omega))
  have hinit : Avoids q (initResidueBlock w bits dfp) := And.intro
    (by show Ne q (dfp + ulookup_ctrl_idx); unfold ulookup_ctrl_idx; omega)
    (by
      show Ne q (dfp + (1 + 2 * w + (2 * bits + 1)))
      have : (1 : Nat) + 2 * w + (2 * bits + 1) < eBase := by omega
      omega)
  have hres : Avoids q
      (shiftGate dfp (coherentResidueSeq w bits pj numWin gp pj Md eBase (eBase + Md) ainv)) :=
    shiftGate_avoids q dfp (by omega) _
      (coherentResidueSeqUpto_avoids_bounded w bits pj numWin gp pj eBase (eBase + Md) (q - dfp)
        ainv hw hbits (by omega) (by omega) Md (fun k hk => by omega))
  exact And.intro (And.intro (And.intro hloop hroute) hinit) hres

/-! ## Section 2. The block layout and the real numP-block fold.

  MIRRORS `coherentResidueVecUpto` (`CoherentResidueVecCorrect.lean:98`): block `j` at base
  `dlogResidueBlockBase j = accSpan accBits + j * dlogResidueWidth`, placed by `shiftGate`.  The
  per-block gate is the M4.5 dlog weld `coherentDlogResidue` with block `j`'s OWN `(gp j, P j, D j)`,
  at the CANONICAL M4.5 residue-side layout `eBase`, `anc = eBase + Md`.  The block width
  `dlogResidueWidth = dlogFootprint + eBase + Md + 1` = one weld's footprint (`dlogResidueFootprint`
  with `anc := eBase + Md`), so consecutive blocks are DISJOINT. -/

/-- The per-block width of one dlog residue weld (= its footprint at the canonical `anc = eBase+Md`). -/
def dlogResidueWidth (w1 Md numWin_dlog eBase : Nat) : Nat :=
  dlogFootprint w1 Md numWin_dlog + eBase + Md + 1

/-- Dlog residue block `j`'s base -- the residue-vector layout (mirrors `residueBlockBase`). -/
def dlogResidueBlockBase (accBits w1 Md numWin_dlog eBase j : Nat) : Nat :=
  accSpan accBits + j * dlogResidueWidth w1 Md numWin_dlog eBase

private theorem dlogResidueBlockBase_succ (accBits w1 Md numWin_dlog eBase n : Nat) :
    dlogResidueBlockBase accBits w1 Md numWin_dlog eBase (n + 1)
      = dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n
        + dlogResidueWidth w1 Md numWin_dlog eBase := by
  unfold dlogResidueBlockBase; ring

/-- **The fold of the first `n` per-prime dlog residue blocks.**  Block `j` placed (via `shiftGate`)
    at `dlogResidueBlockBase j`, carrying its OWN `(gp j, P j, D j)` at the canonical residue-side
    layout (`eBase`, `anc = eBase + Md`).  A REAL `Gate.seq` fold -- the dlog-method analogue of
    `coherentResidueVecUpto`. -/
def coherentDlogResidueVecUpto (accBits w1 Md numWin_dlog w bits numWin eBase : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (n : Nat) : Gate :=
  (List.range n).foldl
    (fun G j => Gate.seq G
      (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
        (coherentDlogResidue (D j) w1 Md numWin_dlog w bits (Pv j) numWin (gp j 0) eBase
          (eBase + Md) (P j)))) Gate.I

/-- **The full coherent dlog residue vector** over all `numP` primes. -/
def coherentDlogResidueVec (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) : Gate :=
  coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv numP

/-! ## Section 2b. The concrete numP-block initial state (each block seeded with its own `|e>`).

  Every block `[accSpan + j*width, accSpan + (j+1)*width)` holds the M4.5 dlog-weld input
  `mulInputOf cuccaroAdder w1 Md numWin_dlog e` (the SAME `e` for all blocks -- the residue vector of
  ONE exponent `e`), which is naturally clean above `dlogFootprint` (`dlogInput_false_above`), so it
  fills the block's `[0, dlogFootprint)` (ctrl + `|e>` register) and leaves the residue workspace
  clean.  ABOVE all blocks (at `accSpan + numP*width`) sits the SHARED `|e>` register holding `e`
  (the physical single copy the Section-6 routing obligation aims each block's read at).  See
  `shared_e_mechanism`: the per-block deliverables below read each block's OWN copy; the shared copy
  is disturbed by NO block (disjointness) and is the target of the named routing sub-lemma. -/

/-- The concrete numP-block init: block `j`'s region holds `mulInputOf cuccaroAdder w1 Md numWin_dlog
    e`, the shared `|e>` (just above the last block, width `numWin_dlog*w1`) holds `e`, else clean. -/
def dlogResidueVecInitState (accBits w1 Md numWin_dlog w bits numWin eBase numP e : Nat) :
    Nat -> Bool := fun p =>
  if p < accSpan accBits then false
  else if p < accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase then
    mulInputOf cuccaroAdder w1 Md numWin_dlog e
      ((p - accSpan accBits) % dlogResidueWidth w1 Md numWin_dlog eBase)
  else if p < accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase + numWin_dlog * w1
    then e.testBit (p - (accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase))
  else false

/-- **The local view of the numP-block init at block `n`, ON the block `[0, width)`, IS
    `mulInputOf ... e`.**  For `q < width`, `dlogResidueBlockBase n + q = accSpan + n*width + q` sits
    in block `n`'s region (`n < numP`), so the init returns `mulInputOf ... ((n*width+q) % width)`,
    and `(n*width+q) % width = q` since `q < width`.  No gap (block width = weld footprint), unlike
    the residue-vec `residueVecInitState_local` -- the dlog weld reads `|e>` inside its OWN block. -/
theorem dlogResidueVecInitState_local (accBits w1 Md numWin_dlog w bits numWin eBase numP e n q : Nat)
    (hn : n < numP) (hq : q < dlogResidueWidth w1 Md numWin_dlog eBase) :
    dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e
        (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n + q)
      = mulInputOf cuccaroAdder w1 Md numWin_dlog e q := by
  have hwpos : 0 < dlogResidueWidth w1 Md numWin_dlog eBase := by
    unfold dlogResidueWidth dlogFootprint; omega
  have hbb : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n
      = accSpan accBits + n * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  have hnle : n * dlogResidueWidth w1 Md numWin_dlog eBase
      <= numP * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
  have hnlt : (n + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
      <= numP * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
  simp only [dlogResidueVecInitState, hbb]
  rw [if_neg (by omega),
      if_pos (by
        have : (n + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
            = n * dlogResidueWidth w1 Md numWin_dlog eBase
              + dlogResidueWidth w1 Md numWin_dlog eBase := by ring
        omega)]
  congr 1
  rw [show accSpan accBits + n * dlogResidueWidth w1 Md numWin_dlog eBase + q - accSpan accBits
        = q + n * dlogResidueWidth w1 Md numWin_dlog eBase by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

/-! ## Section 3. RESOURCE (deliverable 3): T-count = fold-sum of per-block dlog weld counts.

  On the SAME `coherentDlogResidueVec` gate: the fold-SUM of the per-block `coherentDlogResidue`
  T-counts, via the shared `tcount_foldl_seq_sum` (+ `tcount_shiftGate`, relabel-invariant).  Each
  block is `Md = len(UNREDUCED S)` exponent bits wide (the M4.5 `tcount_coherentDlogResidue` shape:
  `numWin_dlog * (2*14*(2^w1-1) + tcount(adder)) + Sum_{k<Md} tcount(coherentMulStep k)`).  Symbolic,
  len(UNREDUCED S) wording preserved. -/

/-- **RESOURCE HEADLINE (deliverable 3).**  The dlog residue vector's T-count is the fold-SUM over
    `j < numP` of each block's `coherentDlogResidue` T-count (relabel-invariant under the block
    `shiftGate`).  On the SAME fold gate; symbolic. -/
theorem tcount_coherentDlogResidueVec (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) :
    Gate.tcount (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
      = ((List.range numP).map (fun j =>
          Gate.tcount (coherentDlogResidue (D j) w1 Md numWin_dlog w bits (Pv j) numWin (gp j 0) eBase
            (eBase + Md) (P j)))).sum := by
  show Gate.tcount (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase
      P D gp Pv numP) = _
  unfold coherentDlogResidueVecUpto
  rw [FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_sum
    (fun j => shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
      (coherentDlogResidue (D j) w1 Md numWin_dlog w bits (Pv j) numWin (gp j 0) eBase
        (eBase + Md) (P j)))
    (List.range numP) Gate.I]
  have hshift : forall j,
      Gate.tcount (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
        (coherentDlogResidue (D j) w1 Md numWin_dlog w bits (Pv j) numWin (gp j 0) eBase
          (eBase + Md) (P j)))
      = Gate.tcount (coherentDlogResidue (D j) w1 Md numWin_dlog w bits (Pv j) numWin (gp j 0) eBase
          (eBase + Md) (P j)) := fun j => tcount_shiftGate _ _
  rw [show (List.range numP).map (fun j =>
        Gate.tcount (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
          (coherentDlogResidue (D j) w1 Md numWin_dlog w bits (Pv j) numWin (gp j 0) eBase
            (eBase + Md) (P j))))
      = (List.range numP).map (fun j =>
        Gate.tcount (coherentDlogResidue (D j) w1 Md numWin_dlog w bits (Pv j) numWin (gp j 0) eBase
          (eBase + Md) (P j))) from List.map_congr_left (fun j _ => hshift j)]
  simp [Gate.tcount]

/-! ## Section 4. PER-BLOCK VALUE (deliverable 2) + DISJOINTNESS, on the concrete init state.

  MIRRORS `coherentResidueVecUpto_correct`.  The fold invariant: running the first `n <= numP` blocks
  on the concrete `dlogResidueVecInitState` leaves each processed block `j < n` decoding to its prime's
  PSEUDO-residue `modexpProd g N (numWin_dlog*w1) e % (Pv j)`, and every wire at/above
  `dlogResidueBlockBase n` (the unprocessed blocks AND the SHARED `|e>` register above them all)
  PRESERVED.  Inducts on `n`; the `j=n` case bridges the local view to `mulInputOf ... e` via
  `applyNat_eq_of_avoids` + `coherentDlogResidue_Avoids_above` (gap-independence off the block's
  footprint), then applies `coherentDlogResidue_value` (M4.5); the `j<n` frame uses `shiftGate_frame`
  (a shifted block fixes wires below its base), and the >= n frame uses `coherentDlogResidue_fixes_above`
  (a block fixes wires above its footprint -- the shared `|e>` is above ALL blocks). -/

/-- The per-prime VALUE side-conditions `coherentDlogResidue_value` consumes for block `j`, at the
    canonical residue-side layout (`anc = eBase + Md`).  BUNDLED so the fold statement is readable;
    each conjunct is the exact hypothesis of the M4.5 value theorem. -/
def DlogResidueBlockValueSide (g N w1 Md numWin_dlog w bits numWin eBase e : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (j : Nat) : Prop :=
  And (Nat.Prime (Pv j))
    (And (2 * Pv j <= 2 ^ bits)
      (And (Nat.Coprime (gp j 0) (Pv j))
        (And (forall k, k < Md ->
              And (P j k < Pv j) ((Mconst (gp j 0) (Pv j) k % Pv j) * P j k % Pv j = 1))
          (And (forall k, k < numWin_dlog * w1 -> (gp j 0) ^ (D j k) % Pv j = Mconst g N k % Pv j)
            ((Finset.sum (Finset.range numWin_dlog)
                (fun k => windowDlog (D j) w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) < 2 ^ Md)))))

/-- **THE DLOG RESIDUE-VECTOR FOLD INVARIANT.**  Each processed block decodes to its prime's pseudo-
    residue; every wire at/above `dlogResidueBlockBase n` is preserved. -/
theorem coherentDlogResidueVecUpto_correct (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase e P D gp Pv j) :
    forall n, n <= numP ->
      And (forall j, j < n ->
          decodeReg (fun i => dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
                + (dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i))) bits
              (Gate.applyNat
                (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv n)
                (dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e))
            = modexpProd g N (numWin_dlog * w1) e % Pv j)
        (forall q, dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n <= q ->
            Gate.applyNat
              (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv n)
              (dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e) q
            = dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e q) := by
  set width := dlogResidueWidth w1 Md numWin_dlog eBase with hwidth
  set init := dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e with hinit
  have hwpos : 0 < width := by rw [hwidth]; unfold dlogResidueWidth dlogFootprint; omega
  have hfootlt : dlogFootprint w1 Md numWin_dlog + modNMulFootprint w bits numWin <= width := by
    rw [hwidth]; unfold dlogResidueWidth; omega
  have hyfit : 1 + 2 * w + (2 * bits + 1) < modNMulFootprint w bits numWin := by
    unfold modNMulFootprint; omega
  intro n
  induction n with
  | zero =>
      intro _
      refine And.intro (fun j hj => absurd hj (by omega)) (fun q _ => ?_)
      show Gate.applyNat Gate.I init q = init q; rw [Gate.applyNat_I]
  | succ n ih =>
      intro hn
      have hnP : n < numP := by omega
      have ihpair := ih (by omega)
      have ihA := ihpair.1
      have ihB := ihpair.2
      set bb := dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n with hbbdef
      have hbbsucc : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase (n + 1) = bb + width :=
        dlogResidueBlockBase_succ accBits w1 Md numWin_dlog eBase n
      set blk := coherentDlogResidue (D n) w1 Md numWin_dlog w bits (Pv n) numWin (gp n 0) eBase
        (eBase + Md) (P n) with hblkdef
      have hsplit : coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv
            (n + 1)
          = Gate.seq (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv
              n) (shiftGate bb blk) := by
        unfold coherentDlogResidueVecUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Fn := Gate.applyNat
        (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv n) init
        with hFndef
      have hs := hside n hnP
      have hpn := hs.1
      have hpn2 := hs.2.1
      have hgpn := hs.2.2.1
      have hinvn := hs.2.2.2.1
      have hDn := hs.2.2.2.2.1
      have hSfitn := hs.2.2.2.2.2
      -- The block-n local view agrees with mulInputOf ... e everywhere ON the block [0, width).
      have hlocalfoot : forall q', q' < width ->
          Fn (q' + bb) = mulInputOf cuccaroAdder w1 Md numWin_dlog e q' := by
        intro q' hq'
        rw [ihB (q' + bb) (by omega), hinit, Nat.add_comm q' bb, hbbdef]
        exact dlogResidueVecInitState_local accBits w1 Md numWin_dlog w bits numWin eBase numP e n q'
          hnP (by rw [hwidth] at hq'; exact hq')
      -- decode of block n from Fn via shift-transport + gap-independence (Avoids off footprint) + M4.5 value.
      have hdecodeN : decodeReg (fun i => bb + (dlogFootprint w1 Md numWin_dlog
            + (1 + 2 * w + (2 * bits + 1) + i))) bits (Gate.applyNat (shiftGate bb blk) Fn)
          = modexpProd g N (numWin_dlog * w1) e % Pv n := by
        rw [hblkdef,
            <- coherentDlogResidue_value (D n) w1 Md numWin_dlog w bits (Pv n) numWin (gp n 0) eBase
              (eBase + Md) e (P n) g N hw hbits hw1 hpn hpn2 heBase (le_refl _) hgpn hinvn hDn
              (by
                show cuccaroAdder.ancClean (mulInputOf cuccaroAdder w1 Md numWin_dlog e) Md (1 + 2 * w1)
                show mulInputOf cuccaroAdder w1 Md numWin_dlog e (1 + 2 * w1) = false
                exact mulInputOf_low cuccaroAdder w1 Md numWin_dlog e _
                  (by unfold ulookup_ctrl_idx; omega)
                  (by rw [show cuccaroAdder.span Md = 2 * Md + 1 from rfl]; omega))
              hSfitn]
        refine decodeReg_congr _ _ _ _ _ (fun i hi => ?_)
        have hlt : dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)
            < dlogFootprint w1 Md numWin_dlog + modNMulFootprint w bits numWin := by
          unfold modNMulFootprint; omega
        rw [Nat.add_comm bb (dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)),
            applyNat_shiftGate_at bb blk Fn (dlogFootprint w1 Md numWin_dlog
              + (1 + 2 * w + (2 * bits + 1) + i))]
        -- block reads at position < weld footprint; make it input-independent off the footprint.
        rw [hblkdef]
        exact applyNat_eq_of_avoids
          (fun q' => dlogResidueFootprint w1 Md numWin_dlog (eBase + Md) <= q')
          (coherentDlogResidue (D n) w1 Md numWin_dlog w bits (Pv n) numWin (gp n 0) eBase
            (eBase + Md) (P n))
          (fun i' => Fn (i' + bb)) (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
          (fun q' hq' => coherentDlogResidue_Avoids_above (D n) w1 Md numWin_dlog w bits (Pv n) numWin
            (gp n 0) eBase (P n) hw hbits hw1 heBase q' hq')
          (fun q' hng => by
            -- off the footprint (q' < dlogResidueFootprint = width): local view = mulInputOf ... e.
            have hq'w : q' < width := by
              unfold dlogResidueFootprint at hng
              have hweq : width = dlogFootprint w1 Md numWin_dlog + (eBase + Md) + 1 := by
                rw [hwidth]; unfold dlogResidueWidth; omega
              omega
            exact hlocalfoot q' hq'w)
          (dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i))
          (by unfold dlogResidueFootprint; omega)
      have hAgoal : forall j, j < n + 1 ->
          decodeReg (fun i => dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
                + (dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i))) bits
              (Gate.applyNat (Gate.seq
                (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv n)
                (shiftGate bb blk)) init)
            = modexpProd g N (numWin_dlog * w1) e % Pv j := by
        intro j hj
        rw [Gate.applyNat_seq, <- hFndef]
        by_cases hjn : j < n
        case pos =>
          rw [<- ihA j hjn]
          refine decodeReg_congr _ _ _ _ _ (fun i hi => ?_)
          rw [shiftGate_frame bb blk Fn _ (by
            have hX : dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i) < width := by
              have : dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)
                  < dlogFootprint w1 Md numWin_dlog + modNMulFootprint w bits numWin := by
                unfold modNMulFootprint; omega
              omega
            have hjw : (j + 1) * width <= n * width := Nat.mul_le_mul_right _ (by omega)
            have hjid : (j + 1) * width = j * width + width := by ring
            have hbbn : bb = accSpan accBits + n * width := hbbdef
            have hbbj : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
                = accSpan accBits + j * width := rfl
            rw [hbbn, hbbj]; omega)]
        case neg =>
          have hjeq : j = n := by omega
          subst hjeq; exact hdecodeN
      have hBgoal : forall q, dlogResidueBlockBase accBits w1 Md numWin_dlog eBase (n + 1) <= q ->
          Gate.applyNat (Gate.seq
              (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv n)
              (shiftGate bb blk)) init q = init q := by
        intro q hq
        rw [hbbsucc] at hq
        rw [Gate.applyNat_seq, <- hFndef]
        have hqbb : bb <= q := by omega
        set r := q - bb with hrdef
        have hqr : q = r + bb := by rw [hrdef]; omega
        rw [hqr, applyNat_shiftGate_at bb blk Fn r]
        -- q >= bb + width, so r >= width > footprint: the block avoids/fixes r.
        rw [hblkdef,
            coherentDlogResidue_fixes_above (D n) w1 Md numWin_dlog w bits (Pv n) numWin (gp n 0) eBase
              (eBase + Md) (P n) hw hbits hw1 heBase (le_refl _) (fun j => Fn (j + bb)) r
              (by
                -- r = q - bb >= width = dlogFootprint + (eBase+Md) + 1 > dlogFootprint + (eBase+Md).
                have hwval : width = dlogFootprint w1 Md numWin_dlog + (eBase + Md) + 1 := by
                  rw [hwidth]; unfold dlogResidueWidth; omega
                have hrw : width <= r := by rw [hrdef]; omega
                omega)]
        exact ihB (r + bb) (by omega)
      rw [hsplit]
      exact And.intro hAgoal hBgoal

/-- **PER-BLOCK VALUE HEADLINE (deliverable 2) -- the full dlog residue vector.**  Every block `j`'s
    residue register decodes to its prime's PSEUDO-residue `modexpProd g N (numWin_dlog*w1) e % (Pv j)`
    (reusing `coherentDlogResidue_value` per block via the fold invariant), AND the SHARED `|e>`
    register above all blocks (and every unprocessed wire) is returned unchanged (DISJOINTNESS,
    PROVEN -- the shared copy is disturbed by no block).  On the concrete `dlogResidueVecInitState`. -/
theorem coherentDlogResidueVec_block_value (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase e P D gp Pv j) :
    And (forall j, j < numP ->
        decodeReg (fun i => dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
              + (dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i))) bits
            (Gate.applyNat
              (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
              (dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e))
          = modexpProd g N (numWin_dlog * w1) e % Pv j)
      (forall q, accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase <= q ->
          Gate.applyNat
            (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
            (dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e) q
          = dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e q) := by
  have h := coherentDlogResidueVecUpto_correct accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N e hw hbits hw1 heBase hside numP (le_refl _)
  have hbb : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase numP
      = accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  rw [hbb] at h
  exact And.intro h.1 h.2

/-! ## Section 5. DISJOINTNESS HEADLINE (deliverable 2): blocks are pairwise disjoint AND leave the
    shared `|e>` untouched -- PROVEN (Avoids/frame), not assumed. -/

/-- **DISJOINTNESS -- a block leaves everything above it (higher blocks + the SHARED `|e>`) fixed.**
    The `>= n` half of the fold invariant, extracted as a standalone frame: after the first `n` blocks
    on the concrete init, every wire at/above block-`n`'s base is unchanged.  In particular (at
    `n := numP`) the SHARED `|e>` register (above all `numP` blocks) is untouched by the whole vector.
    PROVEN via `coherentDlogResidue_fixes_above` + `shiftGate_frame`, NOT assumed. -/
theorem coherentDlogResidueVec_shared_e_preserved
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase e P D gp Pv j)
    (q : Nat) (hq : accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase <= q) :
    Gate.applyNat
        (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e) q
      = dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e q :=
  (coherentDlogResidueVec_block_value accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv
    g N e hw hbits hw1 hnumP heBase hside).2 q hq

/-! ## Section 6. THE SHARED-|e> ROUTING OBLIGATION -- DISCHARGED (concrete T-free loader).

  The deliverables above have each block read its OWN `mulInputOf`-encoded `|e>` (block `j`'s input
  region seeded from the SAME `e`).  To make all blocks read ONE PHYSICAL `|e>` register -- the true
  `coherentResidueVec` shared-`|e>` -- requires ROUTING the shared copy into each block's `dlogLoop1`
  input region.  Unlike `coherentResidueSeq` (whose `|e>`-read is a free `eBase` parameter, so the
  relative-position trick just aims it at the shared base), `coherentDlogResidue` reads `|e>` via its
  OWN `mulInputOf` input -- there is no free `eBase` to aim.  This section DISCHARGES the routing
  obligation with a CONCRETE T-free CNOT/`X` `|e>`-fanout, WITNESSING the `Exists` (so the obligation
  becomes the PROVEN lemma `dlogResidueVecSharedERouting_holds`).

  The construction (mirrors `coherentResidueVec`'s shared-`|e>`):
    * `dlogResidueVecSharedInitState` -- the PHYSICALLY-SHARED init: `|e>` ONLY at
      `sharedEBase = accSpan + numP*width` (bits of `e`), every block region CLEAN (all `false`).
    * `loadSharedEBlock j` -- a T-free CNOT/`X` block-local loader: `X 0` sets the ctrl, and
      `numWin_dlog*w1` CNOTs copy `e`-bit `k` from the shared register (block-relative
      `(numP-j)*width + k`, so absolute `sharedEBase + k` after the block shift) into the block's
      `|e>`-input wire `dlogEBase + k`.  `tcount = 0` (all `X`/`CX`).
    * `dlogEFanout` -- `fold_{j<numP} shiftGate (blockBase j) (loadSharedEBlock j)` -- creates ALL
      the per-block copies from the ONE shared `|e>`.
    * `dlogEUnfanout := Gate.reverse dlogEFanout` -- clears the copies (CNOT/`X` self-inverse).
    * The physically-shared oracle `dlogResidueVecShared := dlogEFanout ; coherentDlogResidueVec ;
      dlogEUnfanout`.

  FULL REVERSIBILITY is delivered (Section 6d): (a) each block decodes to its per-prime pseudo-residue
  (reuse `coherentDlogResidueVec_block_value` -- after fanout the blocks hold their copies), (b) the
  shared `|e>` at `sharedEBase` is preserved (reuse `coherentDlogResidueVec_shared_e_preserved` +
  fanout/unfanout use `sharedEBase` as a read-only CONTROL), (c) every per-block copy AND ctrl bit is
  back to `0` (the block's `|e>`-input is preserved by `coherentDlogResidueVec` via the `dlogLoop1`
  `StepInv` frame, so the copy still equals `e`; the unfanout CNOT with the preserved shared `|e>`
  control clears it, `e XOR e = 0`).  The composed-oracle value theorem carries NO routing hypothesis. -/

/-- The `|e>`-input base of one dlog block: the `numWin_dlog*w1`-bit `|e>` register of
    `mulInputOf cuccaroAdder w1 Md _ e` sits at `[dlogEBase, dlogEBase + numWin_dlog*w1) =
    [dlogEBase, dlogFootprint)`, with `dlogEBase = 1 + 2*w1 + (2*Md + 1)` (`= 1 + 2*w1 +
    cuccaroAdder.span Md`, the y-register base of the generic multiplier). -/
def dlogEBase (w1 Md : Nat) : Nat := 1 + 2 * w1 + (2 * Md + 1)

theorem dlogFootprint_eq_dlogEBase (w1 Md numWin_dlog : Nat) :
    dlogFootprint w1 Md numWin_dlog = dlogEBase w1 Md + numWin_dlog * w1 := by
  unfold dlogFootprint dlogEBase; ring

/-- `mulInputOf cuccaroAdder w1 Md numWin_dlog e` reads `e`-bit `k` at `dlogEBase + k`. -/
theorem mulInputOf_e_bit (w1 Md numWin_dlog e k : Nat) (hk : k < numWin_dlog * w1) :
    mulInputOf cuccaroAdder w1 Md numWin_dlog e (dlogEBase w1 Md + k) = e.testBit k := by
  unfold mulInputOf dlogEBase
  rw [if_neg (by unfold ulookup_ctrl_idx; omega),
      show (1 : Nat) + 2 * w1 + cuccaroAdder.span Md = 1 + 2 * w1 + (2 * Md + 1) from rfl,
      encodeReg_at (1 + 2 * w1 + (2 * Md + 1)) (numWin_dlog * w1) e k hk]

/-- **The physically-shared init.**  `|e>` ONLY at `sharedEBase = accSpan + numP*width` (bits of `e`,
    width `numWin_dlog*w1`); every block region `[accSpan, accSpan + numP*width)` CLEAN (all `false`),
    else `false`.  The fanout below turns this into the per-block-copy `dlogResidueVecInitState`. -/
def dlogResidueVecSharedInitState (accBits w1 Md numWin_dlog eBase numP e : Nat) : Nat -> Bool :=
  fun p =>
    if p < accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase then false
    else if p < accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase + numWin_dlog * w1
      then e.testBit (p - (accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase))
    else false

/-- **The block-local `|e>`-loader** (block-local coordinates on the shifted-down block view).  `X 0`
    sets the block's ctrl; `numWin_dlog*w1` CNOTs copy `e`-bit `k` from the shared register (at
    block-relative `(numP-j)*width + k`) into the block's `|e>`-input wire `dlogEBase + k`.  All
    `X`/`CX`, so `tcount = 0`.  Absolutely, after `shiftGate (blockBase j)`, the control lands at
    `blockBase j + (numP-j)*width + k = sharedEBase + k` for EVERY `j` (the one shared register). -/
def loadSharedEBlock (w1 Md numWin_dlog eBase numP j : Nat) : Gate :=
  (List.range (numWin_dlog * w1)).foldl
    (fun G k => Gate.seq G
      (Gate.CX ((numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase + k) (dlogEBase w1 Md + k)))
    (Gate.X ulookup_ctrl_idx)

/-- **The full `|e>`-fanout**: place each block's loader (via `shiftGate (blockBase j)`) so its shared
    read lands at the common `sharedEBase`.  Creates ALL per-block copies from the ONE shared `|e>`. -/
def dlogEFanout (accBits w1 Md numWin_dlog eBase numP : Nat) : Gate :=
  (List.range numP).foldl
    (fun G j => Gate.seq G
      (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
        (loadSharedEBlock w1 Md numWin_dlog eBase numP j))) Gate.I

/-- **The `|e>`-unfanout** -- clears the copies.  Every atom of the fanout is a self-inverse `X`/`CX`
    and the atoms have pairwise-disjoint targets on a read-only shared control, so the fanout is its
    OWN inverse: `dlogEUnfanout := dlogEFanout` genuinely reverses the copy-loading (`unfanout_clears`
    below proves `applyNat dlogEUnfanout (applyNat dlogEFanout st) = st` on the copy wires). -/
def dlogEUnfanout (accBits w1 Md numWin_dlog eBase numP : Nat) : Gate :=
  dlogEFanout accBits w1 Md numWin_dlog eBase numP

/-! ### 6a. The loader is T-free and reproduces `mulInputOf ... e` from the shared copy. -/

/-- `loadSharedEBlock` is T-free (`X` + CNOT fanout). -/
theorem tcount_loadSharedEBlock (w1 Md numWin_dlog eBase numP j : Nat) :
    Gate.tcount (loadSharedEBlock w1 Md numWin_dlog eBase numP j) = 0 := by
  unfold loadSharedEBlock
  rw [FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_const
    (fun k => Gate.CX ((numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase + k) (dlogEBase w1 Md + k))
    0 (fun _ => rfl)]
  simp [Gate.tcount]

/-- Push `applyNat` through the loader's `seq`-fold (a `foldl` over states, seeded by the `X 0`). -/
theorem applyNat_loadSharedEBlock (w1 Md numWin_dlog eBase numP j : Nat) (f : Nat -> Bool) :
    Gate.applyNat (loadSharedEBlock w1 Md numWin_dlog eBase numP j) f
      = (List.range (numWin_dlog * w1)).foldl
          (fun st k => Gate.applyNat
            (Gate.CX ((numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase + k) (dlogEBase w1 Md + k))
            st) (Gate.applyNat (Gate.X ulookup_ctrl_idx) f) := by
  unfold loadSharedEBlock
  rw [applyNat_foldl_seq
    (fun k => Gate.CX ((numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase + k) (dlogEBase w1 Md + k))
    (List.range (numWin_dlog * w1)) (Gate.X ulookup_ctrl_idx) f]

/-! ### A generic CNOT-fanout fold (source `src k` -> distinct clean target `tgt k`). -/

/-- **CNOT-fanout FRAME.**  A `foldl` of `CX (src k) (tgt k)` fixes any wire that is not one of the
    targets in the list. -/
theorem cxFold_frame (src tgt : Nat -> Nat) :
    forall (L : List Nat) (st0 : Nat -> Bool) (q : Nat),
      (forall k, List.Mem k L -> Ne q (tgt k)) ->
      (L.foldl (fun st k => Gate.applyNat (Gate.CX (src k) (tgt k)) st) st0) q = st0 q
  | [], st0, q, _ => rfl
  | (k0 :: L), st0, q, hq => by
      rw [List.foldl_cons]
      rw [cxFold_frame src tgt L (Gate.applyNat (Gate.CX (src k0) (tgt k0)) st0) q
        (fun k hk => hq k (List.Mem.tail k0 hk))]
      show Gate.applyNat (Gate.CX (src k0) (tgt k0)) st0 q = st0 q
      simp only [Gate.applyNat_CX]
      exact update_neq st0 (tgt k0) q _ (hq k0 (List.Mem.head L))

/-- **CNOT-fanout TARGET (over `List.range n`).**  With the targets pairwise DISTINCT and every
    source DISJOINT from every target (both over `[0, n)`), the fold reads target `tgt k0` (for
    `k0 < n`) as `st0 (tgt k0) XOR st0 (src k0)` -- each target set from its own source, no
    interference.  Induct on `n` via `List.range_succ` (the last window is appended). -/
theorem cxFold_target (src tgt : Nat -> Nat) :
    forall (n : Nat),
      (forall k k', k < n -> k' < n -> Ne k k' -> Ne (tgt k) (tgt k')) ->
      (forall k k', k < n -> k' < n -> Ne (src k) (tgt k')) ->
      forall (st0 : Nat -> Bool) (k0 : Nat), k0 < n ->
        ((List.range n).foldl (fun st k => Gate.applyNat (Gate.CX (src k) (tgt k)) st) st0) (tgt k0)
          = xor (st0 (tgt k0)) (st0 (src k0)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hk0; exact absurd hk0 (by omega)
  | succ n ih =>
      intro hinj hdisj st0 k0 hk0
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set stF := (List.range n).foldl (fun st k => Gate.applyNat (Gate.CX (src k) (tgt k)) st) st0
        with hstF
      by_cases hk0n : k0 = n
      . -- k0 = n (the last, appended window): the earlier fold avoids tgt n (distinct targets).
        rw [hk0n]
        show Gate.applyNat (Gate.CX (src n) (tgt n)) stF (tgt n) = _
        simp only [Gate.applyNat_CX, update_eq]
        have hframe : stF (tgt n) = st0 (tgt n) :=
          cxFold_frame src tgt (List.range n) st0 (tgt n)
            (fun k hk => hinj n k (by omega) (by have := List.mem_range.mp hk; omega)
              (by have := List.mem_range.mp hk; omega))
        have hsrcframe : stF (src n) = st0 (src n) :=
          cxFold_frame src tgt (List.range n) st0 (src n)
            (fun k hk => (fun h => hdisj n k (by omega) (by have := List.mem_range.mp hk; omega)
              (by rw [h])))
        rw [hframe, hsrcframe]
      . -- k0 < n: the last window (index n) has a distinct target/source, then recurse on the fold.
        have hk0lt : k0 < n := by omega
        show Gate.applyNat (Gate.CX (src n) (tgt n)) stF (tgt k0) = _
        simp only [Gate.applyNat_CX]
        rw [update_neq _ _ _ _ (hinj k0 n (by omega) (by omega) (by omega))]
        have hihrw : stF (tgt k0) = xor (st0 (tgt k0)) (st0 (src k0)) := by
          rw [hstF]
          exact ih (fun k k' hk hk' => hinj k k' (by omega) (by omega))
              (fun k k' hk hk' => hdisj k k' (by omega) (by omega)) st0 k0 hk0lt
        rw [hihrw]

/-! ### 6b. The loader reproduces `mulInputOf ... e` from the ONE shared `|e>`.

  The block-local view of the PHYSICALLY-SHARED init at block `j < numP` is: CLEAN on `[0, width)`
  (block region below the shared base), and, at block-relative `(numP-j)*width + k` (which lands
  ABSOLUTELY at `sharedEBase + k`), holds `e.testBit k`.  The loader `X 0 ; CNOT-fanout` turns this
  into `mulInputOf ... e` on `[0, dlogFootprint)`. -/

/-- Block-local shared-init view: below the shared base (in particular the whole block `[0, width)`),
    the physically-shared init reads CLEAN (all `false`). -/
theorem sharedInit_local_clean (accBits w1 Md numWin_dlog eBase numP e j q : Nat) (hj : j < numP)
    (hq : q < dlogResidueWidth w1 Md numWin_dlog eBase) :
    dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e
        (q + dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j) = false := by
  have hjw : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
      <= numP * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
  have hjid : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
      = j * dlogResidueWidth w1 Md numWin_dlog eBase + dlogResidueWidth w1 Md numWin_dlog eBase := by
    ring
  have hbb : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
      = accSpan accBits + j * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  unfold dlogResidueVecSharedInitState
  rw [hbb, if_pos (by omega)]

/-- Block-local shared-init view: at block-relative `(numP-j)*width + k` (`k < numWin_dlog*w1`), the
    physically-shared init reads `e.testBit k` -- the ONE shared copy (absolute `sharedEBase + k`). -/
theorem sharedInit_local_src (accBits w1 Md numWin_dlog eBase numP e j k : Nat) (hj : j < numP)
    (hk : k < numWin_dlog * w1) :
    dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e
        ((numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase + k
          + dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
      = e.testBit k := by
  have hbb : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
      = accSpan accBits + j * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  have hsum : (numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase
      + j * dlogResidueWidth w1 Md numWin_dlog eBase
      = numP * dlogResidueWidth w1 Md numWin_dlog eBase := by
    rw [<- Nat.add_mul]; congr 1; omega
  unfold dlogResidueVecSharedInitState
  rw [hbb, if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

/-- **THE LOADER DISCHARGE (block-local).**  Running `loadSharedEBlock j` on the physically-shared
    init's block-local view reproduces EXACTLY `mulInputOf cuccaroAdder w1 Md numWin_dlog e` on
    `[0, dlogFootprint)` -- from the ONE shared `|e>` (no per-block copy in the input). -/
theorem loadSharedEBlock_correct (accBits w1 Md numWin_dlog eBase numP e j q : Nat)
    (hj : j < numP) (hq : q < dlogFootprint w1 Md numWin_dlog) :
    Gate.applyNat (loadSharedEBlock w1 Md numWin_dlog eBase numP j)
        (fun p => dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e
          (p + dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)) q
      = mulInputOf cuccaroAdder w1 Md numWin_dlog e q := by
  -- Numeric skeleton, exposed to omega everywhere below.
  have hdE : dlogEBase w1 Md = 1 + 2 * w1 + (2 * Md + 1) := rfl
  have hdfp : dlogFootprint w1 Md numWin_dlog = dlogEBase w1 Md + numWin_dlog * w1 :=
    dlogFootprint_eq_dlogEBase w1 Md numWin_dlog
  have hwv : dlogResidueWidth w1 Md numWin_dlog eBase
      = dlogEBase w1 Md + numWin_dlog * w1 + eBase + Md + 1 := by
    unfold dlogResidueWidth; rw [hdfp]
  set width := dlogResidueWidth w1 Md numWin_dlog eBase with hwidth
  have hqlt : q < dlogEBase w1 Md + numWin_dlog * w1 := by rw [hdfp] at hq; exact hq
  have hwbig : dlogEBase w1 Md + numWin_dlog * w1 <= width := by rw [hwv]; omega
  have hw1le : width <= (numP - j) * width := Nat.le_mul_of_pos_left width (by omega)
  -- the single key placement fact: the shared source (at rel (numP-j)*width + k') sits strictly
  -- above the whole block footprint (in particular above every e-input wire dlogEBase + k).
  have hEsrc : forall k', k' < numWin_dlog * w1 ->
      dlogEBase w1 Md + k' < (numP - j) * width := fun k' hk' => by
    have h1 : dlogEBase w1 Md + k' < width := by omega
    exact Nat.lt_of_lt_of_le h1 hw1le
  set bf := (fun p => dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e
    (p + dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)) with hbf
  set src := (fun k => (numP - j) * width + k) with hsrc
  set tgt := (fun k => dlogEBase w1 Md + k) with htgt
  -- clean block-local view on [0, width): both ctrl and e-register are clean.
  have hbf_clean : forall p, p < width -> bf p = false := fun p hp => by
    rw [hbf]
    exact sharedInit_local_clean accBits w1 Md numWin_dlog eBase numP e j p hj (by rw [hwidth] at hp; exact hp)
  have hbf_src : forall k, k < numWin_dlog * w1 -> bf (src k) = e.testBit k := fun k hk => by
    rw [hbf, hsrc]; exact sharedInit_local_src accBits w1 Md numWin_dlog eBase numP e j k hj hk
  -- st0 = X 0 applied to bf.
  set st0 := Gate.applyNat (Gate.X ulookup_ctrl_idx) bf with hst0
  have hst0_ne0 : forall p, Ne p ulookup_ctrl_idx -> st0 p = bf p := fun p hp => by
    rw [hst0]; simp only [Gate.applyNat_X]; exact update_neq _ _ _ _ hp
  have hst0_0 : st0 ulookup_ctrl_idx = true := by
    rw [hst0]; simp only [Gate.applyNat_X, update_eq]
    rw [hbf_clean ulookup_ctrl_idx (by unfold ulookup_ctrl_idx; omega)]; rfl
  rw [applyNat_loadSharedEBlock, <- hst0]
  -- disjointness facts for the CNOT fold on this list (bounded to [0, numWin_dlog*w1)).
  have hinj : forall k k', k < numWin_dlog * w1 -> k' < numWin_dlog * w1 -> Ne k k' ->
      Ne (tgt k) (tgt k') := fun k k' _ _ hk => by
    simp only [htgt]; intro h; apply hk; omega
  have hdisj : forall k k', k < numWin_dlog * w1 -> k' < numWin_dlog * w1 ->
      Ne (src k) (tgt k') := fun k k' _ hk' => by
    simp only [hsrc, htgt]; intro h
    have := hEsrc k' hk'; omega
  have hctrl0 : ulookup_ctrl_idx = 0 := rfl
  have hEpos : 0 < dlogEBase w1 Md := by rw [hdE]; omega
  by_cases hq0 : q = ulookup_ctrl_idx
  . -- ctrl wire: not a target; frame -> st0 0 = true = mulInputOf ctrl.
    subst hq0
    rw [cxFold_frame src tgt (List.range (numWin_dlog * w1)) st0 ulookup_ctrl_idx
      (fun k _ => by simp only [htgt, hctrl0]; omega)]
    rw [hst0_0]; exact (mulInputOf_ctrl cuccaroAdder w1 Md numWin_dlog e).symm
  . by_cases hqe : dlogEBase w1 Md <= q
    . -- e-register: q = dlogEBase + i, i < numWin_dlog*w1; target -> e.testBit i.
      set i := q - dlogEBase w1 Md with hidef
      have hqi : q = dlogEBase w1 Md + i := by rw [hidef]; omega
      have hilt : i < numWin_dlog * w1 := by omega
      rw [hqi, show dlogEBase w1 Md + i = tgt i from rfl,
          cxFold_target src tgt (numWin_dlog * w1) hinj hdisj st0 i hilt]
      rw [hst0_ne0 (tgt i) (by simp only [htgt, hctrl0]; omega),
          hst0_ne0 (src i) (by simp only [hsrc, hctrl0]; have := hEsrc i hilt; omega),
          hbf_clean (tgt i) (by simp only [htgt]; omega), hbf_src i hilt]
      rw [Bool.false_xor]
      exact (mulInputOf_e_bit w1 Md numWin_dlog e i hilt).symm
    . -- other low wire (1 <= q < dlogEBase): not a target; frame -> false = mulInputOf low.
      push Not at hqe
      rw [cxFold_frame src tgt (List.range (numWin_dlog * w1)) st0 q
        (fun k _ => by simp only [htgt]; omega)]
      rw [hst0_ne0 q hq0, hbf_clean q (by omega)]
      exact (mulInputOf_low cuccaroAdder w1 Md numWin_dlog e q hq0
        (by rw [show cuccaroAdder.span Md = 2 * Md + 1 from rfl]; rw [hdE] at hqe; omega)).symm

/-- **THE ROUTING OBLIGATION -- DISCHARGED as a PROVEN lemma.**  There EXISTS a per-block T-free
    `|e>`-loader (`loadSharedEBlock`) that, on the PHYSICALLY-SHARED init (`|e>` only at
    `sharedEBase`), reproduces block `j`'s `mulInputOf`-encoded `|e>`-input from the ONE shared copy.
    This WITNESSES the `Exists` that the old `DlogResidueVecSharedERouting` obligation named -- now a
    theorem, not an open goal. -/
theorem dlogResidueVecSharedERouting_holds (accBits w1 Md numWin_dlog eBase numP e : Nat) :
    Exists (fun (load : Nat -> Gate) =>
      And (forall j, Gate.tcount (load j) = 0)
        (forall j, j < numP -> forall q, q < dlogFootprint w1 Md numWin_dlog ->
          Gate.applyNat (load j)
              (fun p => dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e
                (p + dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)) q
            = mulInputOf cuccaroAdder w1 Md numWin_dlog e q)) :=
  Exists.intro (fun j => loadSharedEBlock w1 Md numWin_dlog eBase numP j)
    (And.intro (fun j => tcount_loadSharedEBlock w1 Md numWin_dlog eBase numP j)
      (fun j hj q hq => loadSharedEBlock_correct accBits w1 Md numWin_dlog eBase numP e j q hj hq))

/-! ### 6c. The fanout turns the physically-shared init into the per-block-copy init.

  `dlogEFanout` (the fold of the block loaders) applied to `dlogResidueVecSharedInitState` equals
  `dlogResidueVecInitState` -- the ONE shared `|e>` is copied into each block.  Proven by a fold
  invariant: after the first `n` block-loaders, wires below `blockBase n` already agree with the
  per-block-copy init, wires at/above `blockBase n` still read the shared init (the shared `|e>`,
  above all blocks, is a read-only control preserved throughout). -/

/-- `dlogResidueVecInitState` and `dlogResidueVecSharedInitState` AGREE on every wire at/above the
    shared base `accSpan + numP*width` (both hold `e` at `[sharedEBase, sharedEBase + numWin_dlog*w1)`
    and `false` above). -/
theorem init_eq_sharedInit_above (accBits w1 Md numWin_dlog w bits numWin eBase numP e q : Nat)
    (hq : accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase <= q) :
    dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e q
      = dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e q := by
  unfold dlogResidueVecInitState dlogResidueVecSharedInitState
  rw [if_neg (show Not (q < accSpan accBits) by omega),
      if_neg (show Not (q < accSpan accBits
        + numP * dlogResidueWidth w1 Md numWin_dlog eBase) by omega),
      if_neg (show Not (q < accSpan accBits
        + numP * dlogResidueWidth w1 Md numWin_dlog eBase) by omega)]

/-- Push `applyNat` through the `dlogEFanout` `seq`-fold (yields a `foldl` over states). -/
theorem applyNat_dlogEFanout (accBits w1 Md numWin_dlog eBase numP : Nat) (f : Nat -> Bool) :
    Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP) f
      = (List.range numP).foldl
          (fun st j => Gate.applyNat
            (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
              (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st) f := by
  unfold dlogEFanout
  rw [applyNat_foldl_seq
    (fun j => shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
      (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) (List.range numP) Gate.I f,
    Gate.applyNat_I]

/-- **The `dlogEFanout` fold invariant.**  After the first `n <= numP` block-loaders on the shared
    init: wires `< blockBase n` agree with the per-block-copy init, wires `>= blockBase n` still read
    the shared init. -/
theorem dlogEFanout_upto (accBits w1 Md numWin_dlog w bits numWin eBase numP e : Nat) :
    forall n, n <= numP -> forall q,
      ((List.range n).foldl
        (fun st j => Gate.applyNat
          (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
            (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st)
        (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e)) q
      = if q < dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n
        then dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e q
        else dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e q := by
  set width := dlogResidueWidth w1 Md numWin_dlog eBase with hwidth
  set init := dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e with hinitd
  set sinit := dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e with hsinitd
  have hwpos : 0 < width := by rw [hwidth]; unfold dlogResidueWidth dlogFootprint; omega
  have hdfplew : dlogFootprint w1 Md numWin_dlog <= width := by
    rw [hwidth]; unfold dlogResidueWidth; omega
  have hdfppos : 0 < dlogFootprint w1 Md numWin_dlog := by unfold dlogFootprint; omega
  intro n
  induction n with
  | zero =>
      intro _ q
      rw [List.range_zero, List.foldl_nil]
      have hbb0 : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase 0 = accSpan accBits := by
        unfold dlogResidueBlockBase; omega
      rw [hbb0]
      by_cases hqa : q < accSpan accBits
      . -- below accSpan: both init and sinit read false.
        rw [if_pos hqa, hinitd, hsinitd]
        unfold dlogResidueVecInitState dlogResidueVecSharedInitState
        rw [if_pos hqa, if_pos (by omega)]
      . rw [if_neg hqa]
  | succ n ih =>
      intro hn q
      have hnP : n < numP := by omega
      have ihn := ih (by omega)
      set bb := dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n with hbbdef
      have hbbsucc : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase (n + 1) = bb + width :=
        dlogResidueBlockBase_succ accBits w1 Md numWin_dlog eBase n
      have hbbn : bb = accSpan accBits + n * width := rfl
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Fn := (List.range n).foldl
        (fun st j => Gate.applyNat
          (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
            (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st) sinit with hFndef
      -- Fn view: below bb agrees with init, at/above bb agrees with sinit.
      have hFn : forall p, Fn p = if p < bb then init p else sinit p := fun p => ihn p
      by_cases hqlo : q < bb
      . -- q < bb: block-n loader (shifted by bb) fixes it; carry the IH's init value.
        rw [shiftGate_frame bb _ Fn q hqlo, hFn q, if_pos hqlo,
            if_pos (by rw [hbbsucc]; omega)]
      . -- q >= bb.
        push Not at hqlo
        have hqbb : bb <= q := hqlo
        set r := q - bb with hrdef
        have hqr : q = r + bb := by omega
        -- the loader's block-local view = sinit's view (IH: Fn = sinit at/above bb).
        have hview : (fun p => Fn (p + bb)) = (fun p => sinit (p + bb)) := by
          funext p; rw [hFn (p + bb), if_neg (by omega)]
        rw [hqr, applyNat_shiftGate_at bb _ Fn r, hview]
        by_cases hrlt : r < dlogFootprint w1 Md numWin_dlog
        . -- inside the loader footprint: reproduces mulInputOf ... e = init on block n.
          rw [loadSharedEBlock_correct accBits w1 Md numWin_dlog eBase numP e n r hnP hrlt]
          rw [if_pos (by
            rw [hbbsucc, Nat.add_comm r bb]
            exact Nat.add_lt_add_left (by omega) bb)]
          have hloc : init (bb + r)
              = mulInputOf cuccaroAdder w1 Md numWin_dlog e r := by
            rw [hinitd, hbbdef]
            exact dlogResidueVecInitState_local accBits w1 Md numWin_dlog w bits numWin
              eBase numP e n r hnP (by rw [hwidth] at hdfplew; omega)
          rw [show r + bb = bb + r by omega, hloc]
        . -- r in [dfp, width) or r >= width: loader fixes r (not ctrl/target), = sinit.
          push Not at hrlt
          have hloadfix : Gate.applyNat (loadSharedEBlock w1 Md numWin_dlog eBase numP n)
              (fun p => sinit (p + bb)) r = sinit (r + bb) := by
            rw [applyNat_loadSharedEBlock]
            rw [cxFold_frame _ _ (List.range (numWin_dlog * w1)) _ r (fun k hk => by
              have hklt := List.mem_range.mp hk
              show Ne r (dlogEBase w1 Md + k)
              rw [dlogFootprint_eq_dlogEBase] at hrlt; omega)]
            simp only [Gate.applyNat_X]
            exact update_neq _ _ _ _ (by unfold ulookup_ctrl_idx; omega)
          rw [hloadfix]
          by_cases hrw : r < width
          . -- r in [dfp, width): block n residue workspace; sinit = false = init (mulInput false).
            rw [if_pos (by rw [hbbsucc, Nat.add_comm r bb]; exact Nat.add_lt_add_left hrw bb)]
            -- init (bb+r) = mulInputOf ... e r = false (r >= dfp); sinit (bb+r) = false.
            have hinitfalse : init (bb + r) = false := by
              rw [hinitd, hbbdef,
                  dlogResidueVecInitState_local accBits w1 Md numWin_dlog w bits numWin eBase numP e
                    n r hnP (by rw [hwidth] at hrw; exact hrw)]
              exact dlogInput_false_above w1 Md numWin_dlog e r hrlt
            have hsinitfalse : sinit (r + bb) = false := by
              rw [show r + bb = r + dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n from
                    by rw [hbbdef], hsinitd]
              exact sharedInit_local_clean accBits w1 Md numWin_dlog eBase numP e n r hnP
                (by rw [hwidth] at hrw; exact hrw)
            rw [hsinitfalse, show r + bb = bb + r by omega, hinitfalse]
          . -- r >= width: q = r + bb >= bb + width = blockBase (n+1); still shared init.
            push Not at hrw
            rw [if_neg (by
              rw [hbbsucc, Nat.add_comm r bb]
              exact Nat.not_lt.mpr (Nat.add_le_add_left hrw bb))]

/-- **THE FANOUT CREATES THE PER-BLOCK COPIES.**  `dlogEFanout` applied to the physically-shared init
    (`|e>` ONLY at `sharedEBase`) EQUALS the per-block-copy `dlogResidueVecInitState` -- the ONE shared
    `|e>` is copied into every block.  This is what lets the composed oracle REUSE
    `coherentDlogResidueVec_block_value`. -/
theorem fanout_creates_copies (accBits w1 Md numWin_dlog w bits numWin eBase numP e : Nat) :
    Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP)
        (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e)
      = dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e := by
  funext q
  rw [applyNat_dlogEFanout,
      dlogEFanout_upto accBits w1 Md numWin_dlog w bits numWin eBase numP e numP (le_refl _) q]
  have hbb : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase numP
      = accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  rw [hbb]
  by_cases hq : q < accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase
  . rw [if_pos hq]
  . rw [if_neg hq]
    exact (init_eq_sharedInit_above accBits w1 Md numWin_dlog w bits numWin eBase numP e q
      (by omega)).symm

/-! ## Section 6d. THE PHYSICALLY-SHARED ORACLE + FULL REVERSIBILITY (the three deliverables).

  `dlogResidueVecShared := dlogEFanout ; coherentDlogResidueVec ; dlogEUnfanout`.  On the physically-
  shared init: (a) each block decodes to its per-prime pseudo-residue, (b) the shared `|e>` is
  preserved, (c) every per-block copy AND ctrl bit is cleared back to 0. -/

/-- **The physically-shared dlog residue-vector oracle.**  fanout the ONE shared `|e>` into the blocks,
    run the per-block-copy residue vector, then unfanout to clear the copies. -/
def dlogResidueVecShared (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) : Gate :=
  Gate.seq (dlogEFanout accBits w1 Md numWin_dlog eBase numP)
    (Gate.seq (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
      (dlogEUnfanout accBits w1 Md numWin_dlog eBase numP))

/-- The block-local loader FIXES every wire `r` that is neither the ctrl (`0`) nor a `|e>`-input
    target (`[dlogEBase, dlogEBase + numWin_dlog*w1) = [dlogEBase, dlogFootprint)`).  In particular it
    fixes the block's residue workspace (`r >= dlogFootprint`) and every shared-control read. -/
theorem loadSharedEBlock_fixes (w1 Md numWin_dlog eBase numP j r : Nat)
    (hr0 : Ne r ulookup_ctrl_idx)
    (hrt : forall k, k < numWin_dlog * w1 -> Ne r (dlogEBase w1 Md + k)) (f : Nat -> Bool) :
    Gate.applyNat (loadSharedEBlock w1 Md numWin_dlog eBase numP j) f r = f r := by
  rw [applyNat_loadSharedEBlock]
  rw [cxFold_frame
    (fun k => (numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase + k)
    (fun k => dlogEBase w1 Md + k) (List.range (numWin_dlog * w1)) _ r
    (fun k hk => hrt k (List.mem_range.mp hk))]
  simp only [Gate.applyNat_X]
  exact update_neq _ _ _ _ hr0

/-- **`dlogEFanout` FIXES every wire `q` that is not any block's ctrl and not in any block's
    `|e>`-input region.**  (Read-only shared controls and every residue-workspace wire are fixed --
    this is what makes the fanout/unfanout leave the residue registers AND the shared `|e>` alone.)
    Fold companion of `loadSharedEBlock_fixes` + `shiftGate` transport. -/
theorem dlogEFanout_fixes (accBits w1 Md numWin_dlog eBase numP q : Nat)
    (hq : forall j, j < numP ->
      And (Ne q (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j))
        (forall k, k < numWin_dlog * w1 ->
          Ne q (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j + dlogEBase w1 Md + k)))
    (f : Nat -> Bool) :
    Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP) f q = f q := by
  rw [applyNat_dlogEFanout]
  suffices h : forall (L : List Nat), (forall j, List.Mem j L -> j < numP) ->
      forall (st0 : Nat -> Bool),
        (L.foldl (fun st j => Gate.applyNat
          (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
            (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st) st0) q = st0 q from
    h (List.range numP) (fun j hj => List.mem_range.mp hj) f
  intro L
  induction L with
  | nil => intro _ st0; rfl
  | cons jh L ih =>
      intro hmem st0
      rw [List.foldl_cons]
      have hjhP : jh < numP := hmem jh (List.Mem.head L)
      have hstep : forall (st : Nat -> Bool), Gate.applyNat
          (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase jh)
            (loadSharedEBlock w1 Md numWin_dlog eBase numP jh)) st q = st q := fun st => by
        set bb := dlogResidueBlockBase accBits w1 Md numWin_dlog eBase jh with hbbdef
        by_cases hqbb : q < bb
        . exact shiftGate_frame bb _ st q hqbb
        . push Not at hqbb
          set r := q - bb with hrdef
          have hqr : q = r + bb := by omega
          rw [hqr, applyNat_shiftGate_at bb _ st r]
          rw [loadSharedEBlock_fixes w1 Md numWin_dlog eBase numP jh r
            (by
              show Ne r ulookup_ctrl_idx
              have := (hq jh hjhP).1; unfold ulookup_ctrl_idx at *; omega)
            (fun k hk => by
              have hkne := (hq jh hjhP).2 k hk
              show Ne r (dlogEBase w1 Md + k)
              omega)]
      rw [ih (fun j hj => hmem j (List.Mem.tail jh hj)), hstep]

/-! ### 6d-i. `coherentDlogResidueVec` PRESERVES each block's `|e>`-input (ctrl + e-register).

  This is the reversibility content the copies-clean deliverable needs (do NOT stop at the forward
  fanout).  `dlogLoop1` reads `|e>` via `copyWindow`, which UNCOPIES -- so the y-register is restored
  (the `StepInv` frame conjunct F); the route/init/residue engine touch only wires `>= dlogFootprint`
  or the adder block `[1+2w1, yBase)`, never the ctrl (`0`) or the `|e>` register `[yBase, dfp)`. -/

/-- `dlogLoop1` on `mulInputOf ... e` PRESERVES every wire OUTSIDE the adder block `[1+2w1, yBase)`
    -- in particular the ctrl (`0`) and the whole `|e>` register `[yBase, dlogFootprint)` (and above).
    The `StepInv` frame conjunct F of the Gray fold (`copyWindow` uncopies the address). -/
theorem dlogLoop1_preserves_input (D : Nat -> Nat) (w1 Md numWin_dlog e p : Nat) (hw1 : 0 < w1)
    (hp : Not (inBlock (1 + 2 * w1) (cuccaroAdder.span Md) p)) :
    Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e) p
      = mulInputOf cuccaroAdder w1 Md numWin_dlog e p := by
  have hclean : cuccaroAdder.ancClean (mulInputOf cuccaroAdder w1 Md numWin_dlog e) Md (1 + 2 * w1) := by
    show mulInputOf cuccaroAdder w1 Md numWin_dlog e (1 + 2 * w1) = false
    exact mulInputOf_low cuccaroAdder w1 Md numWin_dlog e _
      (by unfold ulookup_ctrl_idx; omega)
      (by rw [show cuccaroAdder.span Md = 2 * Md + 1 from rfl]; omega)
  have hinv := (FormalRV.Shor.WindowedCircuit.grayStepInv_foldT cuccaroAdder w1 Md
    (fun k => windowDlog D w1 k) numWin_dlog e hw1 hclean numWin_dlog (le_refl _)).1
  exact hinv p hp

/-- **`coherentDlogResidue` PRESERVES its ctrl (`0`) and its `|e>` register `[yBase, dlogFootprint)`.**
    `dlogLoop1` restores them (frame F); the route/init/shifted-residue engine avoid them (all their
    touched wires are `>= dlogFootprint` or the adder block, never `p = 0` nor `p` in the y-register). -/
theorem coherentDlogResidue_preserves_input (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase : Nat) (ainv : Nat -> Nat) (e p : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hp : Or (p = ulookup_ctrl_idx)
      (And (1 + 2 * w1 + (2 * Md + 1) <= p) (p < dlogFootprint w1 Md numWin_dlog))) :
    Gate.applyNat
        (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase (eBase + Md) ainv)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e) p
      = mulInputOf cuccaroAdder w1 Md numWin_dlog e p := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  have hspan : cuccaroAdder.span Md = 2 * Md + 1 := rfl
  have hyfit : 1 + 2 * w + (2 * bits + 1) < modNMulFootprint w bits numWin := by
    unfold modNMulFootprint; omega
  -- p is below dfp and outside the adder block [1+2w1, yBase); establish the numeric facts.
  have hplt : p < dfp := by
    rcases hp with h | h
    . rw [h]; unfold ulookup_ctrl_idx; rw [hdfp]; unfold dlogFootprint; omega
    . exact h.2
  have hpout : Not (inBlock (1 + 2 * w1) (cuccaroAdder.span Md) p) := by
    rw [hspan]; unfold inBlock
    rcases hp with h | h
    . rw [h]; unfold ulookup_ctrl_idx; omega
    . omega
  -- Peel the seq: coherentDlogResidue = shiftedResidue ; init ; route ; dlogLoop1.
  show Gate.applyNat
      (shiftGate dfp (coherentResidueSeq w bits pj numWin gp pj Md eBase (eBase + Md) ainv))
      (Gate.applyNat (initResidueBlock w bits dfp)
        (Gate.applyNat (routeAccToExp w1 Md (dfp + eBase))
          (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
            (mulInputOf cuccaroAdder w1 Md numWin_dlog e)))) p = _
  -- (a) shifted residue engine avoids p (< dfp).
  rw [shiftGate_frame dfp _ _ p (by rw [hdfp] at hplt; exact hplt)]
  -- (b) init gate avoids p (two X at dfp+{ctrl, yBase} >= dfp > p).
  rw [applyNat_avoids p (initResidueBlock w bits dfp) _
      (And.intro
        (by show Ne p (dfp + ulookup_ctrl_idx); unfold ulookup_ctrl_idx; omega)
        (by show Ne p (dfp + (1 + 2 * w + (2 * bits + 1))); omega))]
  -- (c) route avoids p (acc slots in adder block < yBase or shifted-exp slots >= dfp+eBase > p).
  rw [routeAccToExp_outside w1 Md (dfp + eBase)
      (fun k hk => augendIdx_lt_shifted_eBase w1 Md numWin_dlog eBase k hk) _ p
      (fun k hk => And.intro
        (by
          show Ne p ((1 + 2 * w1) + 2 * k + 1)
          rcases hp with h | h
          . rw [h]; unfold ulookup_ctrl_idx; omega
          . -- p >= yBase = 1+2w1+2Md+1 > augend slot (1+2w1)+2k+1 for k < Md
            have : (1 + 2 * w1) + 2 * k + 1 < 1 + 2 * w1 + (2 * Md + 1) := by omega
            omega)
        (by show Ne p ((dfp + eBase) + k); omega))]
  -- (d) dlogLoop1 preserves p (outside the adder block).
  exact dlogLoop1_preserves_input D w1 Md numWin_dlog e p hw1 hpout

/-- **`coherentDlogResidueVecUpto` PRESERVES every wire at/above `blockBase n`** -- UNCONDITIONALLY
    (no side conditions; pure structural preservation, the part-B invariant of the value fold, split
    out here without the per-prime `hside`).  Each processed block fixes wires above its footprint
    (`coherentDlogResidue_fixes_above`); the newest block also fixes wires below its base
    (`shiftGate_frame`). -/
theorem coherentDlogResidueVecUpto_preserves_above
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (f : Nat -> Bool)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1)
    (heBase : modNMulFootprint w bits numWin <= eBase) :
    forall n, n <= numP -> forall q,
      dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n <= q ->
        Gate.applyNat
          (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv n) f q
        = f q := by
  set width := dlogResidueWidth w1 Md numWin_dlog eBase with hwidth
  have hwpos : 0 < width := by rw [hwidth]; unfold dlogResidueWidth dlogFootprint; omega
  intro n
  induction n with
  | zero => intro _ q _; show Gate.applyNat Gate.I f q = f q; rw [Gate.applyNat_I]
  | succ n ih =>
      intro hn q hq
      have hnP : n < numP := by omega
      set bb := dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n with hbbdef
      have hbbsucc : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase (n + 1) = bb + width :=
        dlogResidueBlockBase_succ accBits w1 Md numWin_dlog eBase n
      rw [hbbsucc] at hq
      set blk := coherentDlogResidue (D n) w1 Md numWin_dlog w bits (Pv n) numWin (gp n 0) eBase
        (eBase + Md) (P n) with hblkdef
      have hsplit : coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv
            (n + 1)
          = Gate.seq (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv
              n) (shiftGate bb blk) := by
        unfold coherentDlogResidueVecUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Fn := Gate.applyNat
        (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv n) f
        with hFndef
      rw [hsplit, Gate.applyNat_seq, <- hFndef]
      have hqbb : bb <= q := by omega
      rw [show q = (q - bb) + bb by omega, applyNat_shiftGate_at bb blk Fn (q - bb), hblkdef,
          coherentDlogResidue_fixes_above (D n) w1 Md numWin_dlog w bits (Pv n) numWin (gp n 0)
            eBase (eBase + Md) (P n) hw hbits hw1 heBase (le_refl _) (fun i => Fn (i + bb))
            (q - bb) (by
              have hwval : width = dlogFootprint w1 Md numWin_dlog + (eBase + Md) + 1 := by
                rw [hwidth]; unfold dlogResidueWidth; omega
              omega)]
      -- reduced to Fn ((q-bb)+bb) = f ((q-bb)+bb); (q-bb)+bb = q, recurse via ih (q >= bb).
      show Fn ((q - bb) + bb) = f ((q - bb) + bb)
      rw [show (q - bb) + bb = q by omega]
      exact ih (by omega) q (by omega)

/-- **`coherentDlogResidueVec` PRESERVES block `j0`'s `|e>`-input (ctrl + e-register).**  On the
    per-block-copy init `dlogResidueVecInitState`, every wire `blockBase j0 + r` with
    (`r = 0` or `yBase <= r < dlogFootprint`) is returned UNCHANGED.  Fold invariant: block `j0`'s own
    gate restores its ctrl/e-register (`coherentDlogResidue_preserves_input`), lower blocks fix it
    (`coherentDlogResidue_fixes_above`), higher blocks fix it (`shiftGate_frame`). -/
theorem coherentDlogResidueVec_preserves_block_input
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (j0 : Nat) (hj0 : j0 < numP) (r : Nat)
    (hr : Or (r = ulookup_ctrl_idx)
      (And (1 + 2 * w1 + (2 * Md + 1) <= r) (r < dlogFootprint w1 Md numWin_dlog))) :
    Gate.applyNat
        (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e)
        (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r)
      = mulInputOf cuccaroAdder w1 Md numWin_dlog e r := by
  set width := dlogResidueWidth w1 Md numWin_dlog eBase with hwidth
  set init := dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e with hinitd
  have hwpos : 0 < width := by rw [hwidth]; unfold dlogResidueWidth dlogFootprint; omega
  have hdfplew : dlogFootprint w1 Md numWin_dlog <= width := by
    rw [hwidth]; unfold dlogResidueWidth; omega
  have hrlt : r < dlogFootprint w1 Md numWin_dlog := by
    rcases hr with h | h
    . rw [h]; unfold ulookup_ctrl_idx; unfold dlogFootprint; omega
    . exact h.2
  have hbbj0 : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0
      = accSpan accBits + j0 * width := rfl
  -- fold invariant: block j0's r-wire equals mulInputOf ... e r after n blocks.
  suffices hinv : forall n, n <= numP ->
      Gate.applyNat
        (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv n)
        init (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r)
      = (if j0 < n then mulInputOf cuccaroAdder w1 Md numWin_dlog e r
         else init (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r)) by
    have h := hinv numP (le_refl _)
    rw [if_pos hj0] at h
    exact h
  intro n
  induction n with
  | zero =>
      intro _
      show Gate.applyNat Gate.I init _ = _
      rw [Gate.applyNat_I, if_neg (by omega)]
  | succ n ih =>
      intro hn
      have hnP : n < numP := by omega
      have ihn := ih (by omega)
      set bb := dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n with hbbdef
      have hbbn : bb = accSpan accBits + n * width := rfl
      have hbbsucc : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase (n + 1) = bb + width :=
        dlogResidueBlockBase_succ accBits w1 Md numWin_dlog eBase n
      set blk := coherentDlogResidue (D n) w1 Md numWin_dlog w bits (Pv n) numWin (gp n 0) eBase
        (eBase + Md) (P n) with hblkdef
      have hsplit : coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv
            (n + 1)
          = Gate.seq (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv
              n) (shiftGate bb blk) := by
        unfold coherentDlogResidueVecUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Fn := Gate.applyNat
        (coherentDlogResidueVecUpto accBits w1 Md numWin_dlog w bits numWin eBase P D gp Pv n) init
        with hFndef
      rw [hsplit, Gate.applyNat_seq, <- hFndef]
      by_cases hj0n : j0 = n
      . -- block n = j0: its own gate restores its ctrl/e-register from the local mulInputOf input.
        rw [if_pos (by omega), hj0n]
        -- block n's absolute wire is bb + r; transport down through shiftGate bb.
        have hlocalfoot : forall q', q' < width ->
            Fn (q' + bb) = mulInputOf cuccaroAdder w1 Md numWin_dlog e q' := by
          intro q' hq'w
          rw [hFndef,
              coherentDlogResidueVecUpto_preserves_above accBits w1 Md numWin_dlog w bits numWin
                eBase numP P D gp Pv init hw hbits hw1 heBase n (by omega) (q' + bb) (by
                  rw [hbbn]; omega),
              hinitd, hbbdef, Nat.add_comm q' (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n)]
          exact dlogResidueVecInitState_local accBits w1 Md numWin_dlog w bits numWin eBase numP e
            n q' hnP (by rw [hwidth] at hq'w; exact hq'w)
        rw [show dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n + r = r + bb from by
              rw [hbbdef]; omega,
            applyNat_shiftGate_at bb blk Fn r, hblkdef]
        -- make the block's read input-independent off its footprint (Avoids above width).
        rw [applyNat_eq_of_avoids
          (fun q' => dlogResidueFootprint w1 Md numWin_dlog (eBase + Md) <= q')
          (coherentDlogResidue (D n) w1 Md numWin_dlog w bits (Pv n) numWin (gp n 0) eBase
            (eBase + Md) (P n))
          (fun i' => Fn (i' + bb)) (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
          (fun q' hq' => coherentDlogResidue_Avoids_above (D n) w1 Md numWin_dlog w bits (Pv n) numWin
            (gp n 0) eBase (P n) hw hbits hw1 heBase q' hq')
          (fun q' hng => by
            have hq'w : q' < width := by
              unfold dlogResidueFootprint at hng
              have hweq : width = dlogFootprint w1 Md numWin_dlog + (eBase + Md) + 1 := by
                rw [hwidth]; unfold dlogResidueWidth; omega
              omega
            exact hlocalfoot q' hq'w)
          r (by unfold dlogResidueFootprint; omega)]
        exact coherentDlogResidue_preserves_input (D n) w1 Md numWin_dlog w bits (Pv n) numWin
          (gp n 0) eBase (P n) e r hw hbits hw1 heBase hr
      . by_cases hj0lt : j0 < n
        . -- j0 already processed (below block n's base): block n fixes block j0's r-wire.
          rw [if_pos (by omega)]
          -- shiftGate bb blk fixes wires < bb; block j0's r-wire < bb.
          rw [shiftGate_frame bb blk Fn _ (by
            have hj0w : (j0 + 1) * width <= n * width := Nat.mul_le_mul_right _ (by omega)
            have hj0id : (j0 + 1) * width = j0 * width + width := by ring
            rw [hbbn, hbbj0]; omega)]
          rw [ihn, if_pos hj0lt]
        . -- j0 not yet processed (j0 = n excluded, so j0 > n): block n fixes it (fixes_above).
          have hj0gt : n < j0 := by omega
          rw [if_neg (by omega)]
          -- block j0's r-wire >= blockBase j0 = bb + (j0-n)*width >= bb + width > bb + dfp + anc.
          have hqbig : bb + width <= dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r := by
            have hj0w : (n + 1) * width <= j0 * width := Nat.mul_le_mul_right _ (by omega)
            have hj0id : (n + 1) * width = n * width + width := by ring
            rw [hbbj0, hbbn]; omega
          set q := dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r with hqdef
          have hqbb : bb <= q := by omega
          rw [show q = (q - bb) + bb by omega, applyNat_shiftGate_at bb blk Fn (q - bb), hblkdef,
              coherentDlogResidue_fixes_above (D n) w1 Md numWin_dlog w bits (Pv n) numWin (gp n 0)
                eBase (eBase + Md) (P n) hw hbits hw1 heBase (le_refl _) (fun i => Fn (i + bb))
                (q - bb) (by
                  have hwval : width = dlogFootprint w1 Md numWin_dlog + (eBase + Md) + 1 := by
                    rw [hwidth]; unfold dlogResidueWidth; omega
                  omega)]
          -- reduced to Fn ((q-bb)+bb) = init ((q-bb)+bb); preserves above bb since (q-bb)+bb >= bb.
          show Fn ((q - bb) + bb) = init ((q - bb) + bb)
          rw [hFndef]
          exact coherentDlogResidueVecUpto_preserves_above accBits w1 Md numWin_dlog w bits numWin
            eBase numP P D gp Pv init hw hbits hw1 heBase n (by omega) ((q - bb) + bb) (by omega)

/-! ### 6d-ii. `dlogEFanout` (= `dlogEUnfanout`) fixes wires at/above the shared base, and residue
    registers -- the frame the composed oracle needs.  Both are neither a block ctrl nor a block
    `|e>`-input; they are read-only shared controls / residue workspace. -/

/-- `dlogEFanout` FIXES every wire at/above the shared base `accSpan + numP*width` (the shared `|e>`
    and everything above it are read-only controls / untouched). -/
theorem dlogEFanout_fixes_shared (accBits w1 Md numWin_dlog eBase numP q : Nat)
    (hq : accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase <= q) (f : Nat -> Bool) :
    Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP) f q = f q := by
  apply dlogEFanout_fixes
  intro j hj
  have hW : 0 < dlogResidueWidth w1 Md numWin_dlog eBase := by
    unfold dlogResidueWidth dlogFootprint; omega
  have hdEw : dlogEBase w1 Md + numWin_dlog * w1 <= dlogResidueWidth w1 Md numWin_dlog eBase := by
    unfold dlogResidueWidth; rw [dlogFootprint_eq_dlogEBase]; omega
  have hbbj : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
      = accSpan accBits + j * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  have hj1 : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
      <= numP * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
  have hj1id : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
      = j * dlogResidueWidth w1 Md numWin_dlog eBase + dlogResidueWidth w1 Md numWin_dlog eBase := by
    ring
  refine And.intro (by rw [hbbj]; omega) (fun k hk => by rw [hbbj]; omega)

/-- **(b) THE SHARED `|e>` IS PRESERVED by the composed oracle.**  fanout/unfanout use `sharedEBase`
    as a read-only CONTROL, and `coherentDlogResidueVec` preserves it
    (`coherentDlogResidueVec_shared_e_preserved`).  On the physically-shared init, every wire at/above
    the shared base is returned unchanged. -/
theorem dlogResidueVecShared_e_preserved
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase e P D gp Pv j)
    (q : Nat) (hq : accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase <= q) :
    Gate.applyNat
        (dlogResidueVecShared accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e) q
      = dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e q := by
  show Gate.applyNat (dlogEUnfanout accBits w1 Md numWin_dlog eBase numP)
      (Gate.applyNat (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP)
          (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e))) q = _
  rw [fanout_creates_copies accBits w1 Md numWin_dlog w bits numWin eBase numP e]
  show Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP)
      (Gate.applyNat (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e)) q = _
  rw [dlogEFanout_fixes_shared accBits w1 Md numWin_dlog eBase numP q hq]
  rw [coherentDlogResidueVec_shared_e_preserved accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N e hw hbits hw1 hnumP heBase hside q hq]
  exact init_eq_sharedInit_above accBits w1 Md numWin_dlog w bits numWin eBase numP e q hq

/-- `dlogEFanout` FIXES a residue-register wire of block `j0` (`blockBase j0 + dfp + s`, `s < bits`):
    it is in block `j0`'s workspace above `dfp`, neither a ctrl nor an `|e>`-input of any block. -/
theorem dlogEFanout_fixes_residue (accBits w1 Md numWin_dlog eBase numP j0 s : Nat)
    (hj0 : j0 < numP) (hs : dlogFootprint w1 Md numWin_dlog + s < dlogResidueWidth w1 Md numWin_dlog eBase)
    (f : Nat -> Bool) :
    Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP) f
        (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + (dlogFootprint w1 Md numWin_dlog + s))
      = f (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0
          + (dlogFootprint w1 Md numWin_dlog + s)) := by
  apply dlogEFanout_fixes
  intro j hj
  have hbbj0 : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0
      = accSpan accBits + j0 * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  have hbbj : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
      = accSpan accBits + j * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  have hdfppos : 0 < dlogFootprint w1 Md numWin_dlog := by unfold dlogFootprint; omega
  rw [hbbj0]
  refine And.intro (by
    rw [hbbj]
    rcases (Nat.lt_trichotomy j0 j) with h | h | h
    . -- j > j0: blockBase j >= blockBase j0 + width > wj0
      have h1 : (j0 + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          <= j * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
      have h2 : (j0 + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          = j0 * dlogResidueWidth w1 Md numWin_dlog eBase
            + dlogResidueWidth w1 Md numWin_dlog eBase := by ring
      omega
    . -- j = j0: ctrl at offset 0, wj0 at offset >= dfp > 0
      subst h; omega
    . -- j < j0: blockBase j + width <= blockBase j0 <= wj0
      have h1 : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          <= j0 * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
      have h2 : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          = j * dlogResidueWidth w1 Md numWin_dlog eBase
            + dlogResidueWidth w1 Md numWin_dlog eBase := by ring
      omega) (fun k hk => by
    rw [hbbj]
    have hkw : dlogEBase w1 Md + k < dlogFootprint w1 Md numWin_dlog := by
      rw [dlogFootprint_eq_dlogEBase]; omega
    rcases (Nat.lt_trichotomy j0 j) with h | h | h
    . have h1 : (j0 + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          <= j * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
      have h2 : (j0 + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          = j0 * dlogResidueWidth w1 Md numWin_dlog eBase
            + dlogResidueWidth w1 Md numWin_dlog eBase := by ring
      omega
    . subst h; omega
    . have h1 : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          <= j0 * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
      have h2 : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          = j * dlogResidueWidth w1 Md numWin_dlog eBase
            + dlogResidueWidth w1 Md numWin_dlog eBase := by ring
      omega)

/-- **(a) THE RESIDUES ARE CORRECT for the composed physically-shared oracle.**  Each block `j`
    decodes to its per-prime pseudo-residue `modexpProd g N (numWin_dlog*w1) e % (Pv j)`, on the
    PHYSICALLY-SHARED init -- reusing `coherentDlogResidueVec_block_value` (after fanout the blocks hold
    their `|e>` copies) and the fact fanout/unfanout FIX the residue registers. -/
theorem dlogResidueVecShared_block_value
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase e P D gp Pv j)
    (j : Nat) (hj : j < numP) :
    decodeReg (fun i => dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
          + (dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i))) bits
        (Gate.applyNat
          (dlogResidueVecShared accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e))
      = modexpProd g N (numWin_dlog * w1) e % Pv j := by
  have hmod : modNMulFootprint w bits numWin = 1 + 2 * w + (2 * bits + 1) + numWin * w + 1 := rfl
  have hfoot : dlogFootprint w1 Md numWin_dlog + modNMulFootprint w bits numWin
      <= dlogResidueWidth w1 Md numWin_dlog eBase := by unfold dlogResidueWidth; omega
  -- unfold the composed circuit and reduce fanout to init.
  have hstep : Gate.applyNat
      (dlogResidueVecShared accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
      (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e)
    = Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP)
        (Gate.applyNat
          (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e)) := by
    show Gate.applyNat (dlogEUnfanout accBits w1 Md numWin_dlog eBase numP)
        (Gate.applyNat (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP)
            (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e))) = _
    unfold dlogEUnfanout
    rw [fanout_creates_copies accBits w1 Md numWin_dlog w bits numWin eBase numP e]
  -- decodeReg agrees with the M-only state (fanout fixes the residue registers).
  rw [hstep]
  rw [decodeReg_ext _ bits _
      (Gate.applyNat
        (coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e))
      (fun i hi => dlogEFanout_fixes_residue accBits w1 Md numWin_dlog eBase numP j
        (1 + 2 * w + (2 * bits + 1) + i) hj (by omega) _)]
  exact (coherentDlogResidueVec_block_value accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N e hw hbits hw1 hnumP heBase hside).1 j hj

/-! ### 6d-iii. COPIES CLEAN -- the unfanout clears every per-block copy AND ctrl bit back to 0.

  This is the reversibility deliverable (do NOT stop at forward loading): on the post-oracle state
  `S2 = coherentDlogResidueVec (init)` -- whose block `j0` ctrl/e-register are STILL the copies of `e`
  (preserved by `coherentDlogResidueVec_preserves_block_input`) and whose shared `|e>` still reads `e`
  (`_shared_e_preserved`) -- the unfanout's `X` clears the ctrl (`NOT true = false`) and its CNOT
  clears each copy (`e XOR e = false`). -/

/-- The PARTIAL fold (first `n` block-loaders) FIXES `q` if `q` is not block `j`'s ctrl nor
    `|e>`-input for any `j` IN the processed prefix `[0, n)`.  Partial-fold companion of
    `dlogEFanout_fixes`. -/
theorem dlogEFanout_upto_fixes (accBits w1 Md numWin_dlog eBase numP : Nat) (f : Nat -> Bool)
    (n : Nat) (hn : n <= numP) (q : Nat)
    (hq : forall j, j < n ->
      And (Ne q (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j))
        (forall k, k < numWin_dlog * w1 ->
          Ne q (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j + dlogEBase w1 Md + k))) :
    ((List.range n).foldl (fun st j => Gate.applyNat
      (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
        (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st) f) q = f q := by
  suffices h : forall (L : List Nat), (forall j, List.Mem j L -> j < n) ->
      forall (st0 : Nat -> Bool),
        (L.foldl (fun st j => Gate.applyNat
          (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
            (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st) st0) q = st0 q from
    h (List.range n) (fun j hj => List.mem_range.mp hj) f
  intro L
  induction L with
  | nil => intro _ st0; rfl
  | cons jh L ih =>
      intro hmem st0
      rw [List.foldl_cons]
      have hjhn : jh < n := hmem jh (List.Mem.head L)
      have hstep : forall (st : Nat -> Bool), Gate.applyNat
          (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase jh)
            (loadSharedEBlock w1 Md numWin_dlog eBase numP jh)) st q = st q := fun st => by
        set bb := dlogResidueBlockBase accBits w1 Md numWin_dlog eBase jh with hbbdef
        by_cases hqbb : q < bb
        . exact shiftGate_frame bb _ st q hqbb
        . push Not at hqbb
          rw [show q = (q - bb) + bb from by omega,
              applyNat_shiftGate_at bb _ st (q - bb)]
          rw [loadSharedEBlock_fixes w1 Md numWin_dlog eBase numP jh (q - bb)
            (by
              show Ne (q - bb) ulookup_ctrl_idx
              have := (hq jh hjhn).1; unfold ulookup_ctrl_idx at *; omega)
            (fun k hk => by
              have hkne := (hq jh hjhn).2 k hk
              show Ne (q - bb) (dlogEBase w1 Md + k); omega)]
      rw [ih (fun j hj => hmem j (List.Mem.tail jh hj)), hstep]

/-- The partial fold fixes block `m`'s `[0, width)` region when `m >= n` (not yet processed) -- in
    particular block `n`'s region is untouched by the first `n` loaders. -/
theorem dlogEFanout_upto_frame (accBits w1 Md numWin_dlog eBase numP : Nat) (f : Nat -> Bool)
    (n : Nat) (hn : n <= numP) (p : Nat) (m : Nat) (hm : n <= m) (hp : p < dlogResidueWidth w1 Md numWin_dlog eBase) :
    ((List.range n).foldl (fun st j => Gate.applyNat
      (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
        (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st) f)
        (p + dlogResidueBlockBase accBits w1 Md numWin_dlog eBase m)
      = f (p + dlogResidueBlockBase accBits w1 Md numWin_dlog eBase m) := by
  apply dlogEFanout_upto_fixes accBits w1 Md numWin_dlog eBase numP f n hn
  intro j hj
  have hbbm : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase m
      = accSpan accBits + m * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  have hbbjj : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
      = accSpan accBits + j * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  have hWpos : 0 < dlogResidueWidth w1 Md numWin_dlog eBase := by
    unfold dlogResidueWidth dlogFootprint; omega
  have hdEw : dlogEBase w1 Md + numWin_dlog * w1 <= dlogResidueWidth w1 Md numWin_dlog eBase := by
    unfold dlogResidueWidth; rw [dlogFootprint_eq_dlogEBase]; omega
  have h1 : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
      <= m * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
  have h2 : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
      = j * dlogResidueWidth w1 Md numWin_dlog eBase + dlogResidueWidth w1 Md numWin_dlog eBase := by
    ring
  refine And.intro (by rw [hbbm, hbbjj]; omega) (fun k hk => by rw [hbbm, hbbjj]; omega)

/-- The partial fold fixes every wire at/above the shared base (no loader writes there). -/
theorem dlogEFanout_upto_shared (accBits w1 Md numWin_dlog eBase numP : Nat) (f : Nat -> Bool)
    (n : Nat) (hn : n <= numP) (q : Nat)
    (hq : accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase <= q) :
    ((List.range n).foldl (fun st j => Gate.applyNat
      (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
        (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st) f) q = f q := by
  apply dlogEFanout_upto_fixes accBits w1 Md numWin_dlog eBase numP f n hn
  intro j hj
  have hbbjj : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
      = accSpan accBits + j * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  have hWpos : 0 < dlogResidueWidth w1 Md numWin_dlog eBase := by
    unfold dlogResidueWidth dlogFootprint; omega
  have hdEw : dlogEBase w1 Md + numWin_dlog * w1 <= dlogResidueWidth w1 Md numWin_dlog eBase := by
    unfold dlogResidueWidth; rw [dlogFootprint_eq_dlogEBase]; omega
  have h1 : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
      <= numP * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
  have h2 : (j + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
      = j * dlogResidueWidth w1 Md numWin_dlog eBase + dlogResidueWidth w1 Md numWin_dlog eBase := by
    ring
  refine And.intro (by rw [hbbjj]; omega) (fun k hk => by rw [hbbjj]; omega)

/-- **The block-local loader CLEARS a state whose ctrl is `true`, whose `|e>` register holds `e`, and
    whose shared source holds `e`.**  `X 0` flips `true -> false`; each CNOT `e XOR e = false`.  The
    reverse of `loadSharedEBlock_correct` (the loader is self-inverse on such a state). -/
theorem loadSharedEBlock_clears (w1 Md numWin_dlog eBase numP j r : Nat) (e : Nat) (st : Nat -> Bool)
    (hctrl : st ulookup_ctrl_idx = true)
    (hereg : forall k, k < numWin_dlog * w1 -> st (dlogEBase w1 Md + k) = e.testBit k)
    (hsrc : forall k, k < numWin_dlog * w1 ->
      st ((numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase + k) = e.testBit k)
    (hbelow : dlogEBase w1 Md + numWin_dlog * w1 <= (numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase)
    (hr : Or (r = ulookup_ctrl_idx)
      (And (dlogEBase w1 Md <= r) (r < dlogEBase w1 Md + numWin_dlog * w1))) :
    Gate.applyNat (loadSharedEBlock w1 Md numWin_dlog eBase numP j) st r = false := by
  set src := (fun k => (numP - j) * dlogResidueWidth w1 Md numWin_dlog eBase + k) with hsrcd
  set tgt := (fun k => dlogEBase w1 Md + k) with htgtd
  set st0 := Gate.applyNat (Gate.X ulookup_ctrl_idx) st with hst0
  have hst0_ne0 : forall p, Ne p ulookup_ctrl_idx -> st0 p = st p := fun p hp => by
    rw [hst0]; simp only [Gate.applyNat_X]; exact update_neq _ _ _ _ hp
  have hst0_0 : st0 ulookup_ctrl_idx = false := by
    rw [hst0]; simp only [Gate.applyNat_X, update_eq, hctrl]; rfl
  have hinj : forall k k', k < numWin_dlog * w1 -> k' < numWin_dlog * w1 -> Ne k k' ->
      Ne (tgt k) (tgt k') := fun k k' _ _ hk => by
    simp only [htgtd]; intro h; apply hk; omega
  have hdisj : forall k k', k < numWin_dlog * w1 -> k' < numWin_dlog * w1 ->
      Ne (src k) (tgt k') := fun k k' _ hk' => by
    simp only [hsrcd, htgtd]; intro h; omega
  rw [applyNat_loadSharedEBlock, <- hst0]
  rcases hr with hr0 | hre
  . -- ctrl: not a target; frame -> st0 0 = false.
    rw [hr0]
    rw [cxFold_frame src tgt (List.range (numWin_dlog * w1)) st0 ulookup_ctrl_idx
      (fun k _ => by simp only [htgtd]; unfold ulookup_ctrl_idx dlogEBase; omega)]
    exact hst0_0
  . -- e-register wire r = dlogEBase + i: target -> st0(tgt i) XOR st0(src i) = e.testBit i XOR e.testBit i = false.
    set i := r - dlogEBase w1 Md with hidef
    have hri : r = dlogEBase w1 Md + i := by omega
    have hilt : i < numWin_dlog * w1 := by omega
    rw [hri, show dlogEBase w1 Md + i = tgt i from rfl,
        cxFold_target src tgt (numWin_dlog * w1) hinj hdisj st0 i hilt]
    rw [hst0_ne0 (tgt i) (by simp only [htgtd]; unfold ulookup_ctrl_idx dlogEBase; omega),
        hst0_ne0 (src i) (by simp only [hsrcd]; unfold ulookup_ctrl_idx; omega)]
    rw [show tgt i = dlogEBase w1 Md + i from rfl, hereg i hilt, hsrcd, hsrc i hilt]
    exact Bool.xor_self (e.testBit i)

/-- **The `dlogEFanout` fold, run on `S2`, CLEARS block `j0`'s copy wire.**  Only block `j0`'s loader
    touches block `j0`'s ctrl/`|e>` region (others fix it, disjoint blocks); block `j0`'s loader reads
    the shared control (untouched by every loader) so it uncopies `e XOR e = 0`.  Fold invariant:
    after `n` blocks, block `j0`'s copy wire is cleared iff `j0 < n`. -/
theorem dlogEFanout_clears (accBits w1 Md numWin_dlog eBase numP : Nat) (e : Nat) (S2 : Nat -> Bool)
    (hctrl : forall j0, j0 < numP -> S2 (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0) = true)
    (hereg : forall j0, j0 < numP -> forall k, k < numWin_dlog * w1 ->
      S2 (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + dlogEBase w1 Md + k) = e.testBit k)
    (hshared : forall k, k < numWin_dlog * w1 ->
      S2 (accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase + k) = e.testBit k)
    (j0 : Nat) (hj0 : j0 < numP) (r : Nat)
    (hr : Or (r = ulookup_ctrl_idx)
      (And (dlogEBase w1 Md <= r) (r < dlogEBase w1 Md + numWin_dlog * w1))) :
    Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP) S2
        (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r) = false := by
  rw [applyNat_dlogEFanout]
  have hrlt : r < dlogFootprint w1 Md numWin_dlog := by
    rw [dlogFootprint_eq_dlogEBase]
    rcases hr with h | h
    . rw [h]; unfold ulookup_ctrl_idx dlogEBase; omega
    . omega
  have hW : 0 < dlogResidueWidth w1 Md numWin_dlog eBase := by
    unfold dlogResidueWidth dlogFootprint; omega
  have hdEw : dlogEBase w1 Md + numWin_dlog * w1 <= dlogResidueWidth w1 Md numWin_dlog eBase := by
    unfold dlogResidueWidth; rw [dlogFootprint_eq_dlogEBase]; omega
  -- fold invariant: block j0's copy wire is cleared iff j0 has been processed.
  suffices hinv : forall n, n <= numP ->
      ((List.range n).foldl (fun st j => Gate.applyNat
        (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
          (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st) S2)
        (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r)
      = if j0 < n then false
        else S2 (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r) by
    have h := hinv numP (le_refl _); rw [if_pos hj0] at h; exact h
  intro n
  induction n with
  | zero => intro _; rw [List.range_zero, List.foldl_nil, if_neg (by omega)]
  | succ n ih =>
      intro hn
      have hnP : n < numP := by omega
      have ihn := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Gn := (List.range n).foldl (fun st j => Gate.applyNat
        (shiftGate (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j)
          (loadSharedEBlock w1 Md numWin_dlog eBase numP j)) st) S2 with hGndef
      set bb := dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n with hbbdef
      have hbbn : bb = accSpan accBits + n * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
      have hbbj0 : dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0
          = accSpan accBits + j0 * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
      set W := dlogResidueWidth w1 Md numWin_dlog eBase with hWd
      by_cases hj0n : j0 = n
      . -- block n = j0: its loader CLEARS its copy wire.
        rw [if_pos (by omega), hj0n]
        -- Gn agrees with S2 on block n's [0, width) region and the shared control (both untouched).
        have hGn_reg : forall p, p < W -> Gn (p + bb) = S2 (p + bb) := by
          intro p hp
          rw [hGndef]
          exact dlogEFanout_upto_frame accBits w1 Md numWin_dlog eBase numP S2 n (by omega) p
            n (le_refl n) (by rw [hWd] at hp; exact hp)
        have hGn_shared : forall k, k < numWin_dlog * w1 ->
            Gn (accSpan accBits + numP * W + k) = S2 (accSpan accBits + numP * W + k) := by
          intro k hk
          rw [hGndef]
          exact dlogEFanout_upto_shared accBits w1 Md numWin_dlog eBase numP S2 n (by omega)
            (accSpan accBits + numP * W + k) (by rw [hWd]; omega)
        rw [show dlogResidueBlockBase accBits w1 Md numWin_dlog eBase n + r = r + bb from by
              rw [hbbdef]; omega,
            applyNat_shiftGate_at bb (loadSharedEBlock w1 Md numWin_dlog eBase numP n) Gn r]
        exact loadSharedEBlock_clears w1 Md numWin_dlog eBase numP n r e (fun p => Gn (p + bb))
          (by
            show Gn (ulookup_ctrl_idx + bb) = true
            rw [hGn_reg ulookup_ctrl_idx (by unfold ulookup_ctrl_idx; omega)]
            show S2 (ulookup_ctrl_idx + bb) = true
            rw [show ulookup_ctrl_idx + bb = bb from by unfold ulookup_ctrl_idx; omega, hbbdef]
            exact hctrl n hnP)
          (fun k hk => by
            show Gn (dlogEBase w1 Md + k + bb) = e.testBit k
            rw [hGn_reg (dlogEBase w1 Md + k) (by omega)]
            show S2 (dlogEBase w1 Md + k + bb) = e.testBit k
            rw [show dlogEBase w1 Md + k + bb = bb + dlogEBase w1 Md + k from by rw [hbbdef]; omega,
                hbbdef]
            exact hereg n hnP k hk)
          (fun k hk => by
            have hnwle : n * dlogResidueWidth w1 Md numWin_dlog eBase
                <= numP * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
            have h3 : (numP - n) * dlogResidueWidth w1 Md numWin_dlog eBase
                + n * dlogResidueWidth w1 Md numWin_dlog eBase
                = numP * dlogResidueWidth w1 Md numWin_dlog eBase := by
              rw [Nat.sub_mul, Nat.sub_add_cancel hnwle]
            have hbbn' : bb = accSpan accBits + n * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
            have hpos : (numP - n) * dlogResidueWidth w1 Md numWin_dlog eBase + k + bb
                = accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase + k := by
              rw [hbbn']; omega
            show Gn ((numP - n) * dlogResidueWidth w1 Md numWin_dlog eBase + k + bb) = e.testBit k
            rw [hpos]
            have hshr := hGn_shared k hk
            rw [hWd] at hshr
            rw [hshr]
            have hsh := hshared k hk
            rw [hWd] at hsh
            exact hsh)
          (by
            have hle : dlogResidueWidth w1 Md numWin_dlog eBase
                <= (numP - n) * dlogResidueWidth w1 Md numWin_dlog eBase :=
              Nat.le_mul_of_pos_left _ (by omega)
            have hdEw' : dlogEBase w1 Md + numWin_dlog * w1
                <= dlogResidueWidth w1 Md numWin_dlog eBase := by
              unfold dlogResidueWidth; rw [dlogFootprint_eq_dlogEBase]; omega
            omega) hr
      . by_cases hj0lt : j0 < n
        . -- j0 already processed: block n fixes block j0's copy wire (disjoint blocks).
          rw [if_pos (by omega)]
          rw [shiftGate_frame bb _ Gn _ (by
            have h1 : (j0 + 1) * W <= n * W := Nat.mul_le_mul_right _ (by omega)
            have h2 : (j0 + 1) * W = j0 * W + W := by ring
            rw [hbbn, hbbj0]
            rw [dlogFootprint_eq_dlogEBase] at hrlt; omega)]
          rw [ihn, if_pos hj0lt]
        . -- j0 not processed (j0 > n): block n fixes block j0's copy wire.
          have hj0gt : n < j0 := by omega
          rw [if_neg (by omega)]
          set q := dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r with hqdef
          have hqbb : bb + W <= q := by
            have h1 : (n + 1) * W <= j0 * W := Nat.mul_le_mul_right _ (by omega)
            have h2 : (n + 1) * W = n * W + W := by ring
            rw [hqdef, hbbj0, hbbn]; omega
          rw [show q = (q - bb) + bb from by omega,
              applyNat_shiftGate_at bb (loadSharedEBlock w1 Md numWin_dlog eBase numP n) Gn (q - bb)]
          rw [loadSharedEBlock_fixes w1 Md numWin_dlog eBase numP n (q - bb)
            (by show Ne (q - bb) ulookup_ctrl_idx; unfold ulookup_ctrl_idx; omega)
            (fun k hk => by show Ne (q - bb) (dlogEBase w1 Md + k); rw [hWd] at hdEw; omega)]
          show Gn ((q - bb) + bb) = S2 ((q - bb) + bb)
          rw [show (q - bb) + bb = q from by omega, hqdef, ihn, if_neg (by omega)]

/-- **(c) COPIES CLEAN -- the composed oracle returns every per-block `|e>`-copy AND ctrl bit to 0.**
    The FULL-REVERSIBILITY deliverable (not just forward loading): `coherentDlogResidueVec` PRESERVES
    each block's ctrl/`|e>`-register (`_preserves_block_input`) and the shared `|e>`
    (`_shared_e_preserved`), so on `S2` the copies still equal `e` and the shared source still equals
    `e`; the unfanout `X` clears each ctrl (`NOT true = 0`) and its CNOT clears each copy
    (`e XOR e = 0`).  Every block `j0`'s ctrl (`blockBase j0`) and `|e>`-copy wire
    (`blockBase j0 + dlogEBase + k`) is `false`. -/
theorem dlogResidueVecShared_copies_clean
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase e P D gp Pv j)
    (j0 : Nat) (hj0 : j0 < numP) (r : Nat)
    (hr : Or (r = ulookup_ctrl_idx)
      (And (dlogEBase w1 Md <= r) (r < dlogEBase w1 Md + numWin_dlog * w1))) :
    Gate.applyNat
        (dlogResidueVecShared accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e)
        (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r) = false := by
  set M := coherentDlogResidueVec accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv with hMd
  set init := dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e with hinitd
  set S2 := Gate.applyNat M init with hS2d
  -- reduce the composed oracle to  dlogEFanout (S2)  via fanout_creates_copies + unfanout = fanout.
  have hstep : Gate.applyNat
      (dlogResidueVecShared accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
      (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e)
    = Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP) S2 := by
    show Gate.applyNat (dlogEUnfanout accBits w1 Md numWin_dlog eBase numP)
        (Gate.applyNat M
          (Gate.applyNat (dlogEFanout accBits w1 Md numWin_dlog eBase numP)
            (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP e))) = _
    unfold dlogEUnfanout
    rw [hMd, fanout_creates_copies accBits w1 Md numWin_dlog w bits numWin eBase numP e]
  rw [hstep]
  -- S2's ctrl/e-register are the preserved copies; its shared control is the preserved |e>.
  have hSctrl : forall m, m < numP ->
      S2 (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase m) = true := fun m hm => by
    rw [hS2d, hMd,
        show dlogResidueBlockBase accBits w1 Md numWin_dlog eBase m
          = dlogResidueBlockBase accBits w1 Md numWin_dlog eBase m + ulookup_ctrl_idx from by
            unfold ulookup_ctrl_idx; omega,
        hinitd]
    rw [coherentDlogResidueVec_preserves_block_input accBits w1 Md numWin_dlog w bits numWin eBase
      numP P D gp Pv e hw hbits hw1 heBase m hm ulookup_ctrl_idx (Or.inl rfl)]
    exact mulInputOf_ctrl cuccaroAdder w1 Md numWin_dlog e
  have hSereg : forall m, m < numP -> forall k, k < numWin_dlog * w1 ->
      S2 (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase m + dlogEBase w1 Md + k)
        = e.testBit k := fun m hm k hk => by
    rw [hS2d, hMd,
        show dlogResidueBlockBase accBits w1 Md numWin_dlog eBase m + dlogEBase w1 Md + k
          = dlogResidueBlockBase accBits w1 Md numWin_dlog eBase m + (dlogEBase w1 Md + k) from by omega,
        hinitd]
    rw [coherentDlogResidueVec_preserves_block_input accBits w1 Md numWin_dlog w bits numWin eBase
      numP P D gp Pv e hw hbits hw1 heBase m hm (dlogEBase w1 Md + k)
      (Or.inr (And.intro (by unfold dlogEBase; omega)
        (by rw [dlogFootprint_eq_dlogEBase]; omega)))]
    exact mulInputOf_e_bit w1 Md numWin_dlog e k hk
  have hSshared : forall k, k < numWin_dlog * w1 ->
      S2 (accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase + k) = e.testBit k :=
    fun k hk => by
    rw [hS2d, hMd,
        coherentDlogResidueVec_shared_e_preserved accBits w1 Md numWin_dlog w bits numWin eBase numP
          P D gp Pv g N e hw hbits hw1 hnumP heBase hside
          (accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase + k) (by omega)]
    show dlogResidueVecInitState accBits w1 Md numWin_dlog w bits numWin eBase numP e _ = _
    unfold dlogResidueVecInitState
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  exact dlogEFanout_clears accBits w1 Md numWin_dlog eBase numP e S2 hSctrl hSereg hSshared j0 hj0 r hr

/-! ## Section 7. Axiom audit: every headline is #verify_clean (subset of
    {propext, Classical.choice, Quot.sound}). -/

#verify_clean coherentDlogResidue_fixes_above
#verify_clean coherentDlogResidue_Avoids_above
#verify_clean coherentResidueSeq_avoids_above_anc
#verify_clean tcount_coherentDlogResidueVec
#verify_clean dlogResidueVecInitState_local
#verify_clean coherentDlogResidueVecUpto_correct
#verify_clean coherentDlogResidueVec_block_value
#verify_clean coherentDlogResidueVec_shared_e_preserved
-- Section 6 (GAP-2 M5b DISCHARGE): the routing obligation is now a PROVEN lemma, and the
-- physically-shared oracle is FULLY REVERSIBLE (residues correct; |e> preserved; copies clean).
#verify_clean tcount_loadSharedEBlock
#verify_clean loadSharedEBlock_correct
#verify_clean dlogResidueVecSharedERouting_holds
#verify_clean fanout_creates_copies
#verify_clean coherentDlogResidue_preserves_input
#verify_clean coherentDlogResidueVec_preserves_block_input
#verify_clean dlogResidueVecShared_block_value
#verify_clean dlogResidueVecShared_e_preserved
#verify_clean dlogResidueVecShared_copies_clean

/-! ## Section 8. Committed non-vacuity witness (re-checked every build) -- GENUINE numP = 2.

  A real TWO-prime dlog residue vector: `numP = 2`, DISTINCT primes `Pv = [7, 11]`, per-prime
  generators `gp 0 = 3` (prim. root mod 7), `gp 1 = 2` (prim. root mod 11), per-prime dlog tables
  `D 0 = [2, 0]`, `D 1 = [1, 0]` (each `gp^(D k) % pj = Mconst g N k % pj` for the SHARED `g=2, N=3`),
  per-prime inverse tables `P 0 = [5, 4]`, `P 1 = [6, 3]`.  Layout `w1 = 2` (so `w1 >= 2`),
  `numWin_dlog = 1`, `Md = 2`; residue side `w = 5`, `bits = 5`, `numWin = 1`, `eBase = 28`
  (`>= modNMulFootprint 5 5 1 = 28`).  Exponent `e = 1`.  Both blocks decode to their prime's
  pseudo-residue `modexpProd 2 3 2 1 % pj = 2 % pj`: block 0 -> `2 % 7 = 2`, block 1 -> `2 % 11 = 2`
  -- NO assumed hypothesis (every side-condition by `decide`).  A genuine multi-prime instance
  (numP = 2), NOT numP = 1. -/

/-- The committed 2-prime side conditions hold for both blocks (`decide`-checked). -/
example : forall j, j < 2 ->
    DlogResidueBlockValueSide 2 3 2 2 1 5 5 1 28 1
      (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
      (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
      (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0) j := by
  intro j hj
  interval_cases j <;>
    refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
      (And.intro (fun k hk => by interval_cases k <;> exact And.intro (by decide) (by decide))
        (And.intro (fun k hk => by interval_cases k <;> decide) (by decide)))))

/-- **The full 2-prime dlog residue vector: both blocks decode to their pseudo-residue.**  block 0 ->
    `2 % 7 = 2`, block 1 -> `2 % 11 = 2`, on the concrete `dlogResidueVecInitState`, at numP = 2.  NO
    assumed hypothesis -- the side conditions are the `decide`-checked witness above. -/
example :
    And (decodeReg (fun i => dlogResidueBlockBase 0 2 2 1 28 0
            + (dlogFootprint 2 2 1 + (1 + 2 * 5 + (2 * 5 + 1) + i))) 5
          (Gate.applyNat (coherentDlogResidueVec 0 2 2 1 5 5 1 28 2
              (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
              (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
              (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0))
            (dlogResidueVecInitState 0 2 2 1 5 5 1 28 2 1)) = 2)
      (decodeReg (fun i => dlogResidueBlockBase 0 2 2 1 28 1
            + (dlogFootprint 2 2 1 + (1 + 2 * 5 + (2 * 5 + 1) + i))) 5
          (Gate.applyNat (coherentDlogResidueVec 0 2 2 1 5 5 1 28 2
              (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
              (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
              (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0))
            (dlogResidueVecInitState 0 2 2 1 5 5 1 28 2 1)) = 2) := by
  have hside : forall j, j < 2 ->
      DlogResidueBlockValueSide 2 3 2 2 1 5 5 1 28 1
        (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
        (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
        (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0) j := by
    intro j hj
    interval_cases j <;>
      refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
        (And.intro (fun k hk => by interval_cases k <;> exact And.intro (by decide) (by decide))
          (And.intro (fun k hk => by interval_cases k <;> decide) (by decide)))))
  have hc := coherentDlogResidueVec_block_value 0 2 2 1 5 5 1 28 2
    (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
    (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
    (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0) 2 3 1
    (by decide) (by decide) (by decide) (by decide) (by decide) hside
  exact And.intro
    (by rw [hc.1 0 (by decide)]; decide)
    (by rw [hc.1 1 (by decide)]; decide)

/-- **The PHYSICALLY-SHARED oracle at numP = 2: FULLY REVERSIBLE (all three deliverables).**  On the
    physically-shared init (`|e>` ONLY at `sharedEBase`, all blocks clean), the composed
    `dlogResidueVecShared` (fanout ; residue vector ; unfanout): (a) both blocks decode to their
    pseudo-residue `2 % 7 = 2`, `2 % 11 = 2`; (b) the shared `|e>` register is preserved; (c) every
    block's ctrl AND `|e>`-copy is cleared to 0.  NO assumed hypothesis (the same `decide`-checked
    side conditions), at a GENUINE two-prime instance (numP = 2), NOT numP = 1. -/
example :
    And (And (decodeReg (fun i => dlogResidueBlockBase 0 2 2 1 28 0
              + (dlogFootprint 2 2 1 + (1 + 2 * 5 + (2 * 5 + 1) + i))) 5
            (Gate.applyNat (dlogResidueVecShared 0 2 2 1 5 5 1 28 2
                (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
                (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
                (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0))
              (dlogResidueVecSharedInitState 0 2 2 1 28 2 1)) = 2)
          (decodeReg (fun i => dlogResidueBlockBase 0 2 2 1 28 1
              + (dlogFootprint 2 2 1 + (1 + 2 * 5 + (2 * 5 + 1) + i))) 5
            (Gate.applyNat (dlogResidueVecShared 0 2 2 1 5 5 1 28 2
                (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
                (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
                (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0))
              (dlogResidueVecSharedInitState 0 2 2 1 28 2 1)) = 2))
      (And (Gate.applyNat (dlogResidueVecShared 0 2 2 1 5 5 1 28 2
                (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
                (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
                (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0))
              (dlogResidueVecSharedInitState 0 2 2 1 28 2 1)
              (dlogResidueBlockBase 0 2 2 1 28 0) = false)
          (Gate.applyNat (dlogResidueVecShared 0 2 2 1 5 5 1 28 2
                (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
                (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
                (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0))
              (dlogResidueVecSharedInitState 0 2 2 1 28 2 1)
              (dlogResidueBlockBase 0 2 2 1 28 1 + dlogEBase 2 2) = false)) := by
  have hside : forall j, j < 2 ->
      DlogResidueBlockValueSide 2 3 2 2 1 5 5 1 28 1
        (fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0)
        (fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0)
        (fun j _ => [3, 2].getD j 0) (fun j => [7, 11].getD j 0) j := by
    intro j hj
    interval_cases j <;>
      refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
        (And.intro (fun k hk => by interval_cases k <;> exact And.intro (by decide) (by decide))
          (And.intro (fun k hk => by interval_cases k <;> decide) (by decide)))))
  refine And.intro (And.intro
    (dlogResidueVecShared_block_value 0 2 2 1 5 5 1 28 2 _ _ _ _ 2 3 1
      (by decide) (by decide) (by decide) (by decide) (by decide) hside 0 (by decide))
    (dlogResidueVecShared_block_value 0 2 2 1 5 5 1 28 2 _ _ _ _ 2 3 1
      (by decide) (by decide) (by decide) (by decide) (by decide) hside 1 (by decide)))
    (And.intro
      (dlogResidueVecShared_copies_clean 0 2 2 1 5 5 1 28 2 _ _ _ _ 2 3 1
        (by decide) (by decide) (by decide) (by decide) (by decide) hside 0 (by decide) 0
        (Or.inl rfl))
      (dlogResidueVecShared_copies_clean 0 2 2 1 5 5 1 28 2 _ _ _ _ 2 3 1
        (by decide) (by decide) (by decide) (by decide) (by decide) hside 1 (by decide)
        (dlogEBase 2 2) (Or.inr (And.intro (by omega) (by decide)))))

end FormalRV.CFS

#verify_clean FormalRV.CFS.dlogFootprint_eq_dlogEBase
#verify_clean FormalRV.CFS.mulInputOf_e_bit
#verify_clean FormalRV.CFS.applyNat_loadSharedEBlock
#verify_clean FormalRV.CFS.cxFold_frame
#verify_clean FormalRV.CFS.cxFold_target
#verify_clean FormalRV.CFS.sharedInit_local_clean
#verify_clean FormalRV.CFS.sharedInit_local_src
#verify_clean FormalRV.CFS.init_eq_sharedInit_above
#verify_clean FormalRV.CFS.applyNat_dlogEFanout
#verify_clean FormalRV.CFS.dlogEFanout_upto
#verify_clean FormalRV.CFS.loadSharedEBlock_fixes
#verify_clean FormalRV.CFS.dlogEFanout_fixes
#verify_clean FormalRV.CFS.dlogLoop1_preserves_input
#verify_clean FormalRV.CFS.coherentDlogResidueVecUpto_preserves_above
#verify_clean FormalRV.CFS.dlogEFanout_fixes_shared
#verify_clean FormalRV.CFS.dlogEFanout_fixes_residue
#verify_clean FormalRV.CFS.dlogEFanout_upto_fixes
#verify_clean FormalRV.CFS.dlogEFanout_upto_frame
#verify_clean FormalRV.CFS.dlogEFanout_upto_shared
#verify_clean FormalRV.CFS.loadSharedEBlock_clears
#verify_clean FormalRV.CFS.dlogEFanout_clears
