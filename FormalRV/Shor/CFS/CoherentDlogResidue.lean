/-
  FormalRV.Shor.CFS.CoherentDlogResidue -- GAP-2 Milestone 4.5 for the Gidney 2025 (2505.15917)
  CFS formalization: the COHERENT WELD, with the residue engine RELAID-OUT ABOVE dlogLoop1's
  footprint so the reconstruction discharges UNCONDITIONALLY.

  ## The relayout (why hrecon is now PROVABLE, not carried)

  The prior version left the residue engine at base 0, OVERLAPPING dlogLoop1's block (both claim
  ulookup_ctrl_idx = 0 and a y-register at the same base), and residueInitState demanded the residue
  block = mulInputOf cuccaroAdder w bits numWin 1 BELOW the footprint -- a block dlogLoop1 never
  writes.  So the reconstruction  routeAccToExp o dlogLoop1 (input) = residueInitState S  was
  UNPROVABLE as stated (two engines fighting for the same wires).

  We fix it with a SHIFT-BASED relayout.  ONE syntactic `Gate.seq`:

    coherentDlogResidue := dlogLoop1 cuccaroAdder D w1 Md numWin_dlog
                         ; routeAccToExp w1 Md (dlogFootprint + eBase)   -- route S up to the SHIFTED exp
                         ; initResidueBlock w bits numWin dlogFootprint  -- write residue block = 1 (COUNTED)
                         ; shiftGate dlogFootprint (coherentResidueSeq ... eBase ...)

  where  dlogFootprint w1 Md numWin_dlog = 1 + 2*w1 + (2*Md+1) + numWin_dlog*w1  is the highest wire
  dlogLoop1 touches (the top of its y-register).  The residue engine sits ENTIRELY above it.

  KEY FRAMING INSIGHT.  `shiftGate dlogFootprint g` acts ONLY on wires >= dlogFootprint
  (`applyNat_shiftGate_at`: `applyNat (shiftGate b g) f (i+b) = applyNat g (fun j => f (j+b)) i`).  So
  dlogLoop1's DIRTY block [0, dlogFootprint) is FRAMED OUT of the shifted residue engine's view, and
  hrecon reduces to the SHIFTED-region equality
    (fun j => F (j + dlogFootprint)) = residueInitState w bits numWin eBase Md S
  where F is the state after init.  Its THREE halves are all PROVEN:
    (i)   block  j < modNMulFootprint : = mulInputOf cuccaroAdder w bits numWin 1 j
          -- dlogLoop1 leaves [dlogFootprint,..) CLEAN (WellTyped at dlogFootprint => fixes it, and
          the encoded |e> input reads false there); route AVOIDS the block; initResidueBlock writes it.
    (ii)  exponent  eBase <= j < eBase+Md : = S.testBit (j-eBase)
          -- routeAccToExp_at_exp re-based to (dlogFootprint+eBase) deposits accumulator bit k at
          dlogFootprint+eBase+k; dlogLoop1_value + decodeReg_testBit read that bit as S.testBit k;
          init avoids the exponent region.
    (iii) else : false -- dlogLoop1 clean, route/init avoid.

  ## Closure

    * dlogFootprint >= dlogLoop1's footprint is PROVEN (`dlogLoop1_fixes_above`, from a real
      `dlogLoop1_wellTyped` + `wellTyped_avoids`), NOT assumed.
    * initResidueBlock is a REAL COUNTED gate (two X gates), IN the seq, IN the tcount (contributing
      +0 Toffoli honestly), and `initResidueBlock_writes` proves it sets the clean block to
      mulInputOf ... 1.
    * the adapter is RE-BASED BY INSTANTIATION (routeAccToExp_at_exp/_outside at eBase :=
      dlogFootprint+eBase), NOT re-proven.
    * DISJOINTNESS via real Avoids / shiftGate_avoids / shiftGate_avoids_below.
    * hrecon is DISCHARGED UNCONDITIONALLY (`coherentDlogResidue_reconstruction`) and the value
      theorems LOSE the hypothesis (`coherentDlogResidue_residue` / `coherentDlogResidue_value`).
    * tcount on the SAME object, symbolic, len(UNREDUCED S) wording preserved.

  This file is ASCII-only (no Unicode anywhere, including comments).  No sorry/admit/axiom/native_decide.
-/
import FormalRV.Shor.CFS.DlogLoop1
import FormalRV.Shor.CFS.CoherentResidueFold
import FormalRV.Shor.CFS.GatherExp
import FormalRV.Shor.CFS.DlogWindowed
import FormalRV.Shor.CFS.DiscreteLogReduction
import FormalRV.Shor.CFS.CombineExpBridgeFrames
import FormalRV.Arithmetic.GateShift

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic (shiftGate)

/-! ## Section 1. The routing adapter `routeAccToExp` (SWAP-permutation, reused GatherExp SWAP).

  `dlogLoop1` leaves the windowed dlog sum in the cuccaro accumulator: bit `k` sits at
  `cuccaroAdder.augendIdx (1+2*w1) k = (1+2*w1)+2k+1`.  `coherentResidueSeq` reads exponent bit `k`
  at the CONTIGUOUS wire `eBase+k`.  The adapter folds `SWAP (augendIdx (1+2*w1) k) (eBase+k)` over
  `k<Md`.  With the accumulator region strictly below `eBase` (`hbelow`), the `Md` swaps are on
  pairwise-disjoint pairs (a product of `Md` disjoint transpositions).  We reuse the SWAP primitive
  and its complete semantics from `GatherExp.lean`. -/

/-- **The routing adapter.** Fold `SWAP (cuccaroAdder.augendIdx (1+2*w1) k) (eBase+k)` over `k<Md` --
    moves the accumulator bits to exactly where `coherentResidueSeq` reads its exponent. -/
def routeAccToExp (w1 Md eBase : Nat) : Gate :=
  (List.range Md).foldl
    (fun G k => Gate.seq G (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k))) Gate.I

/-- Push `applyNat` through the `routeAccToExp` `seq`-fold (yields a `foldl` over states). -/
theorem applyNat_routeAccToExp (w1 Md eBase : Nat) (f : Nat -> Bool) :
    Gate.applyNat (routeAccToExp w1 Md eBase) f
      = (List.range Md).foldl
          (fun st k => Gate.applyNat (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k)) st) f := by
  unfold routeAccToExp
  rw [applyNat_foldl_seq (fun k => SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k))
    (List.range Md) Gate.I f]
  simp only [Gate.applyNat_I]

/-! ### 1.1 Fold invariants (arbitrary index list). -/

/-- **The routing fold fixes any wire outside every swap pair** in the index list `L`
    (accumulator region strictly below `eBase`). -/
theorem routeFold_outside (w1 Md eBase : Nat)
    (hbelow : forall k, k < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) k < eBase) :
    forall (L : List Nat), (forall k, List.Mem k L -> k < Md) -> forall (f : Nat -> Bool) (q : Nat),
      (forall k, List.Mem k L -> And (Ne q (cuccaroAdder.augendIdx (1 + 2 * w1) k)) (Ne q (eBase + k))) ->
      L.foldl (fun st k => Gate.applyNat (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k)) st)
        f q = f q := by
  intro L
  induction L with
  | nil => intro _ f q _; rfl
  | cons k0 L' ih =>
    intro hbound f q hq
    simp only [List.foldl_cons]
    have hpair : Ne (cuccaroAdder.augendIdx (1 + 2 * w1) k0) (eBase + k0) := by
      have := hbelow k0 (hbound k0 List.mem_cons_self); omega
    have hqhead := hq k0 List.mem_cons_self
    rw [ih (fun k hk => hbound k (List.mem_cons_of_mem k0 hk))
        (Gate.applyNat (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k0) (eBase + k0)) f) q
        (fun k hk => hq k (List.mem_cons_of_mem k0 hk))]
    exact swap_at_other _ _ hpair f q hqhead.1 hqhead.2

/-- **The routing fold reads the accumulator bit at the exponent slot.** For `k0 in L` (Nodup), the
    folded state at `eBase+k0` equals `f (augendIdx (1+2w1) k0)` -- the accumulator slot holding
    dlog-sum bit `k0`. -/
theorem routeFold_at_exp (w1 Md eBase : Nat)
    (hbelow : forall k, k < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) k < eBase) :
    forall (L : List Nat), (forall k, List.Mem k L -> k < Md) -> L.Nodup ->
      forall (f : Nat -> Bool) (k0 : Nat), List.Mem k0 L ->
      L.foldl (fun st k => Gate.applyNat (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k)) st)
        f (eBase + k0) = f (cuccaroAdder.augendIdx (1 + 2 * w1) k0) := by
  intro L
  induction L with
  | nil => intro _ _ f k0 hmem; exact absurd hmem List.not_mem_nil
  | cons kh L' ih =>
    intro hbound hnodup f k0 hmem
    simp only [List.foldl_cons]
    have hkh : kh < Md := hbound kh List.mem_cons_self
    have hpairh : Ne (cuccaroAdder.augendIdx (1 + 2 * w1) kh) (eBase + kh) := by
      have := hbelow kh hkh; omega
    rw [List.nodup_cons] at hnodup
    have hkh_notin := hnodup.1
    have hnodup' := hnodup.2
    have hk0M : k0 < Md := hbound k0 hmem
    by_cases hcase : k0 = kh
    . subst hcase
      rw [routeFold_outside w1 Md eBase hbelow L'
          (fun k hk => hbound k (List.mem_cons_of_mem k0 hk))
          (Gate.applyNat (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k0) (eBase + k0)) f) (eBase + k0)
          (fun k hk => by
            have hkM : k < Md := hbound k (List.mem_cons_of_mem k0 hk)
            have hbk := hbelow k hkM
            have hne : Ne k k0 := fun h => hkh_notin (by rw [h] at hk; exact hk)
            exact And.intro (by omega) (by omega))]
      exact swap_at_b _ _ hpairh f
    . have hmem' : List.Mem k0 L' := by
        rcases List.mem_cons.mp hmem with h | h
        . exact absurd h hcase
        . exact h
      rw [ih (fun k hk => hbound k (List.mem_cons_of_mem kh hk)) hnodup'
        (Gate.applyNat (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) kh) (eBase + kh)) f) k0 hmem']
      have hbk0 := hbelow k0 hk0M
      have hne1 : Ne (cuccaroAdder.augendIdx (1 + 2 * w1) k0) (cuccaroAdder.augendIdx (1 + 2 * w1) kh) := by
        show Ne ((1 + 2 * w1) + 2 * k0 + 1) ((1 + 2 * w1) + 2 * kh + 1)
        have : Ne k0 kh := hcase; omega
      have hne2 : Ne (cuccaroAdder.augendIdx (1 + 2 * w1) k0) (eBase + kh) := by omega
      exact swap_at_other _ _ hpairh f (cuccaroAdder.augendIdx (1 + 2 * w1) k0) hne1 hne2

/-- **The routing fold deposits the old exponent value at the accumulator slot.** For `k0 in L`
    (Nodup), the folded state at `augendIdx (1+2w1) k0` equals `f (eBase+k0)`.  (The adapter is a
    pure swap: the accumulator slot receives whatever occupied the exponent slot -- clean/false in
    `residueInitState`, so the accumulator is cleared after routing.) -/
theorem routeFold_at_acc (w1 Md eBase : Nat)
    (hbelow : forall k, k < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) k < eBase) :
    forall (L : List Nat), (forall k, List.Mem k L -> k < Md) -> L.Nodup ->
      forall (f : Nat -> Bool) (k0 : Nat), List.Mem k0 L ->
      L.foldl (fun st k => Gate.applyNat (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k)) st)
        f (cuccaroAdder.augendIdx (1 + 2 * w1) k0) = f (eBase + k0) := by
  intro L
  induction L with
  | nil => intro _ _ f k0 hmem; exact absurd hmem List.not_mem_nil
  | cons kh L' ih =>
    intro hbound hnodup f k0 hmem
    simp only [List.foldl_cons]
    have hkh : kh < Md := hbound kh List.mem_cons_self
    have hpairh : Ne (cuccaroAdder.augendIdx (1 + 2 * w1) kh) (eBase + kh) := by
      have := hbelow kh hkh; omega
    rw [List.nodup_cons] at hnodup
    have hkh_notin := hnodup.1
    have hnodup' := hnodup.2
    have hk0M : k0 < Md := hbound k0 hmem
    by_cases hcase : k0 = kh
    . subst hcase
      rw [routeFold_outside w1 Md eBase hbelow L'
          (fun k hk => hbound k (List.mem_cons_of_mem k0 hk))
          (Gate.applyNat (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k0) (eBase + k0)) f)
          (cuccaroAdder.augendIdx (1 + 2 * w1) k0)
          (fun k hk => by
            have hkM : k < Md := hbound k (List.mem_cons_of_mem k0 hk)
            have hbk := hbelow k hkM
            have hbk0 := hbelow k0 hk0M
            have hne : Ne k k0 := fun h => hkh_notin (by rw [h] at hk; exact hk)
            refine And.intro ?_ (by omega)
            show Ne ((1 + 2 * w1) + 2 * k0 + 1) ((1 + 2 * w1) + 2 * k + 1)
            omega)]
      exact swap_at_a _ _ hpairh f
    . have hmem' : List.Mem k0 L' := by
        rcases List.mem_cons.mp hmem with h | h
        . exact absurd h hcase
        . exact h
      rw [ih (fun k hk => hbound k (List.mem_cons_of_mem kh hk)) hnodup'
        (Gate.applyNat (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) kh) (eBase + kh)) f) k0 hmem']
      have hbk0 := hbelow k0 hk0M
      have hne1 : Ne (eBase + k0) (cuccaroAdder.augendIdx (1 + 2 * w1) kh) := by
        show Ne (eBase + k0) ((1 + 2 * w1) + 2 * kh + 1)
        have hbkh : (1 + 2 * w1) + 2 * kh + 1 < eBase := hbelow kh hkh
        omega
      have hne2 : Ne (eBase + k0) (eBase + kh) := by
        have : Ne k0 kh := hcase; omega
      exact swap_at_other _ _ hpairh f (eBase + k0) hne1 hne2

/-! ### 1.2 Top-level `routeAccToExp` action (over `List.range Md`). -/

/-- **The adapter ROUTES accumulator bit `k` into the exponent-read slot `eBase+k`.**  The crux
    routing correctness: after the adapter, wire `eBase+k` (where `coherentResidueSeq` reads exponent
    bit `k`) holds the OLD accumulator bit `augendIdx (1+2w1) k` (where `dlogLoop1` left dlog-sum bit
    `k`).  PROVEN, not assumed. -/
theorem routeAccToExp_at_exp (w1 Md eBase : Nat)
    (hbelow : forall k, k < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) k < eBase)
    (f : Nat -> Bool) (k : Nat) (hk : k < Md) :
    Gate.applyNat (routeAccToExp w1 Md eBase) f (eBase + k)
      = f (cuccaroAdder.augendIdx (1 + 2 * w1) k) := by
  rw [applyNat_routeAccToExp]
  exact routeFold_at_exp w1 Md eBase hbelow (List.range Md)
    (fun j hj => List.mem_range.mp hj) List.nodup_range f k (List.mem_range.mpr hk)

/-- **The adapter DEPOSITS the old exponent value into accumulator slot `k`.**  After the adapter,
    the accumulator slot `augendIdx (1+2w1) k` holds the OLD exponent-slot value `f (eBase+k)`. -/
theorem routeAccToExp_at_acc (w1 Md eBase : Nat)
    (hbelow : forall k, k < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) k < eBase)
    (f : Nat -> Bool) (k : Nat) (hk : k < Md) :
    Gate.applyNat (routeAccToExp w1 Md eBase) f (cuccaroAdder.augendIdx (1 + 2 * w1) k)
      = f (eBase + k) := by
  rw [applyNat_routeAccToExp]
  exact routeFold_at_acc w1 Md eBase hbelow (List.range Md)
    (fun j hj => List.mem_range.mp hj) List.nodup_range f k (List.mem_range.mpr hk)

/-- **The adapter fixes every wire outside the two swapped regions** (accumulator + exponent). -/
theorem routeAccToExp_outside (w1 Md eBase : Nat)
    (hbelow : forall k, k < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) k < eBase)
    (f : Nat -> Bool) (q : Nat)
    (hq : forall k, k < Md -> And (Ne q (cuccaroAdder.augendIdx (1 + 2 * w1) k)) (Ne q (eBase + k))) :
    Gate.applyNat (routeAccToExp w1 Md eBase) f q = f q := by
  rw [applyNat_routeAccToExp]
  exact routeFold_outside w1 Md eBase hbelow (List.range Md)
    (fun j hj => List.mem_range.mp hj) f q (fun k hk => hq k (List.mem_range.mp hk))

/-! ### 1.3 Well-typedness, self-inverse, and resource of the adapter. -/

/-- **`routeAccToExp` is well-typed** at any `dim` housing both regions (`eBase+Md <= dim`, and the
    accumulator region strictly below `eBase`). -/
theorem routeAccToExp_wellTyped (w1 Md eBase dim : Nat)
    (hbelow : forall k, k < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) k < eBase)
    (hdim : eBase + Md <= dim) (h0 : 0 < dim) :
    Gate.WellTyped dim (routeAccToExp w1 Md eBase) := by
  unfold routeAccToExp
  refine FormalRV.BQAlgo.WindowedModNShor.wellTyped_foldl_seq_range _ Md dim h0 (fun k hk => ?_)
  have hbk := hbelow k hk
  exact swap_wellTyped (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k) dim
    (by omega) (by omega) (by omega)

/-- **`routeAccToExp` is self-inverse** (accumulator region strictly below `eBase`): applying it
    twice restores the state (a product of `Md` disjoint transpositions). -/
theorem routeAccToExp_involution (w1 Md eBase : Nat)
    (hbelow : forall k, k < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) k < eBase)
    (f : Nat -> Bool) :
    Gate.applyNat (routeAccToExp w1 Md eBase) (Gate.applyNat (routeAccToExp w1 Md eBase) f) = f := by
  funext q
  by_cases hd : exists k, And (k < Md) (q = cuccaroAdder.augendIdx (1 + 2 * w1) k)
  . refine Exists.elim hd (fun k hk => ?_)
    have hkM := hk.1
    have hqeq := hk.2
    rw [hqeq, routeAccToExp_at_acc w1 Md eBase hbelow _ k hkM,
        routeAccToExp_at_exp w1 Md eBase hbelow f k hkM]
  . by_cases hr : exists k, And (k < Md) (q = eBase + k)
    . refine Exists.elim hr (fun k hk => ?_)
      have hkM := hk.1
      have hqeq := hk.2
      rw [hqeq, routeAccToExp_at_exp w1 Md eBase hbelow _ k hkM,
          routeAccToExp_at_acc w1 Md eBase hbelow f k hkM]
    . have hdneg : forall k, k < Md -> Ne q (cuccaroAdder.augendIdx (1 + 2 * w1) k) := by
        intro k hkM hcon; exact hd (Exists.intro k (And.intro hkM hcon))
      have hrneg : forall k, k < Md -> Ne q (eBase + k) := by
        intro k hkM hcon; exact hr (Exists.intro k (And.intro hkM hcon))
      have hq : forall k, k < Md -> And (Ne q (cuccaroAdder.augendIdx (1 + 2 * w1) k)) (Ne q (eBase + k)) :=
        fun k hkM => And.intro (hdneg k hkM) (hrneg k hkM)
      rw [routeAccToExp_outside w1 Md eBase hbelow _ q hq,
          routeAccToExp_outside w1 Md eBase hbelow f q hq]

/-- **The adapter avoids any wire disjoint from both swapped regions** (`Avoids` form -- for framing
    through `initResidueBlock`'s residue-block writes). -/
theorem routeAccToExp_Avoids (w1 Md eBase q : Nat)
    (hq : forall k, k < Md -> And (Ne q (cuccaroAdder.augendIdx (1 + 2 * w1) k)) (Ne q (eBase + k))) :
    Avoids q (routeAccToExp w1 Md eBase) := by
  unfold routeAccToExp
  suffices h : forall (l : List Nat) (G0 : Gate), Avoids q G0 ->
      (forall k, List.Mem k l -> k < Md) ->
      Avoids q (l.foldl (fun G k => Gate.seq G
        (SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k))) G0) by
    exact h (List.range Md) Gate.I trivial (fun k hk => List.mem_range.mp hk)
  intro l
  induction l with
  | nil => intro G0 h _; exact h
  | cons k l ih =>
    intro G0 h hbound
    refine ih _ (And.intro h ?_) (fun j hj => hbound j (List.mem_cons_of_mem k hj))
    have := hq k (hbound k List.mem_cons_self)
    exact SWAP_avoids q (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k) this.1 this.2

/-- **The adapter is T-free.**  Every `SWAP` is 3 CNOTs (`tcount 0`), so the whole fold has
    `tcount = 0` -- the routing costs zero T-gates. -/
theorem tcount_routeAccToExp (w1 Md eBase : Nat) :
    Gate.tcount (routeAccToExp w1 Md eBase) = 0 := by
  unfold routeAccToExp
  rw [FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_const
    (fun k => SWAP (cuccaroAdder.augendIdx (1 + 2 * w1) k) (eBase + k)) 0 (fun _ => rfl)]
  simp [Gate.tcount]

/-! ## Section 2. dlogLoop1's footprint: well-typedness + the "fixes above" frame.

  `dlogLoop1 cuccaroAdder D w1 Md numWin_dlog` = the Gray-code windowed loop
  `grayWindowedMulCircuitTOf cuccaroAdder w1 Md (fun k => windowDlog D w1 k) numWin_dlog`, whose
  layout is ctrl=0; address `1..2w1-1`; AND-anc `2..2w1`; adder at `1+2w1` (span `2*Md+1`); y-register
  at `1+2w1+(2*Md+1)` holding `numWin_dlog*w1` bits.  So the highest wire it touches is
  `1+2w1+(2*Md+1)+numWin_dlog*w1 - 1`, giving the footprint below. -/

/-- **dlogLoop1's footprint**: the first wire STRICTLY ABOVE everything `dlogLoop1` touches (the top
    of its `numWin_dlog*w1`-bit y-register). -/
def dlogFootprint (w1 Md numWin_dlog : Nat) : Nat :=
  1 + 2 * w1 + (2 * Md + 1) + numWin_dlog * w1

open FormalRV.BQAlgo.WindowedModNShor (copyWindow_wellTyped wellTyped_foldl_seq_range)

/-- The Gray-code lookup-add over Cuccaro is well-typed (read ; add ; read). -/
theorem grayLookupAddAtOf_cuccaro_wellTyped (w bits : Nat) (T : Nat -> Nat) (q_start dim : Nat)
    (hw : 0 < w) (hq : 2 * w <= q_start) (hdim : q_start + (2 * bits + 1) <= dim) :
    Gate.WellTyped dim (grayLookupAddAtOf cuccaroAdder w bits T bits q_start) := by
  have hread : Gate.WellTyped dim (grayLookupReadAt w (cuccaroAdder.addendIdx q_start) bits T) := by
    refine grayLookupReadAt_wellTyped w bits (cuccaroAdder.addendIdx q_start) T dim hw (by omega)
      (fun jj _ => And.intro ?_ ?_)
    . rw [show cuccaroAdder.addendIdx q_start jj = q_start + 2 * jj + 2 from rfl]; omega
    . rw [show cuccaroAdder.addendIdx q_start jj = q_start + 2 * jj + 2 from rfl]; omega
  have hadd : Gate.WellTyped dim (cuccaroAdder.circuit bits q_start) :=
    Gate.wellTyped_le (cuccaroAdder.wellTyped bits q_start)
      (by rw [show cuccaroAdder.span bits = 2 * bits + 1 from rfl]; omega)
  exact And.intro (And.intro hread hadd) hread

/-- One Gray-code window step over Cuccaro is well-typed at the true footprint dim. -/
theorem grayWindowStepTOf_cuccaro_wellTyped (w bits : Nat) (T : Nat -> Nat)
    (numWin j dim : Nat) (hw : 0 < w) (hj : j < numWin)
    (hdim : 1 + 2 * w + (2 * bits + 1) + numWin * w <= dim) :
    Gate.WellTyped dim
      (grayWindowStepTOf cuccaroAdder w bits T bits (1 + 2 * w)
        (1 + 2 * w + cuccaroAdder.span bits) j) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hjw : j * w + w <= numWin * w := by
    calc j * w + w = (j + 1) * w := by ring
      _ <= numWin * w := Nat.mul_le_mul_right w hj
  have hcw : Gate.WellTyped dim
      (copyWindow w (1 + 2 * w + cuccaroAdder.span bits) j) := by
    rw [hspan]
    refine copyWindow_wellTyped w (1 + 2 * w + (2 * bits + 1)) j dim (by omega)
      (fun i hi => ?_) (fun i hi => by omega)
    have : j * w + i < numWin * w := by omega
    omega
  have hla : Gate.WellTyped dim (grayLookupAddAtOf cuccaroAdder w bits T bits (1 + 2 * w)) :=
    grayLookupAddAtOf_cuccaro_wellTyped w bits T (1 + 2 * w) dim hw (by omega) (by omega)
  unfold grayWindowStepTOf
  rw [hspan]
  exact And.intro (And.intro hcw hla) hcw

/-- **`dlogLoop1` is well-typed at exactly `dlogFootprint`.**  A REAL `WellTyped` witness (mirrors the
    faithful `windowedMulCircuitOf_cuccaro_wellTyped`, Gray leaf) -- so `dlogFootprint` is PROVEN to be
    at/above dlogLoop1's actual footprint, not assumed. -/
theorem dlogLoop1_wellTyped (D : Nat -> Nat) (w1 Md numWin_dlog dim : Nat) (hw : 0 < w1)
    (hdim : dlogFootprint w1 Md numWin_dlog <= dim) :
    Gate.WellTyped dim (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog) := by
  unfold dlogLoop1 grayWindowedMulCircuitTOf grayWindowedMulTOf
  refine wellTyped_foldl_seq_range _ numWin_dlog dim (by unfold dlogFootprint at hdim; omega)
    (fun j hj => ?_)
  exact grayWindowStepTOf_cuccaro_wellTyped w1 Md (fun v => windowDlog D w1 j v) numWin_dlog j dim hw hj
    (by unfold dlogFootprint at hdim; omega)

/-- **dlogLoop1 fixes every wire `>= dlogFootprint`.**  The footprint frame the relayout needs: at
    every wire at/above `dlogFootprint`, `dlogLoop1` acts as the identity (from `dlogLoop1_wellTyped`
    at `dim := dlogFootprint` and `wellTyped_avoids` + `applyNat_avoids`). -/
theorem dlogLoop1_fixes_above (D : Nat -> Nat) (w1 Md numWin_dlog q : Nat) (hw : 0 < w1)
    (hq : dlogFootprint w1 Md numWin_dlog <= q) (f : Nat -> Bool) :
    Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog) f q = f q :=
  applyNat_avoids q _ f
    (wellTyped_avoids (dlogFootprint w1 Md numWin_dlog) q hq _
      (dlogLoop1_wellTyped D w1 Md numWin_dlog (dlogFootprint w1 Md numWin_dlog) hw (le_refl _)))

/-! ## Section 3. The counted residue-block init gate.

  The residue engine's canonical initial state has the residue block (below its footprint) equal to
  `mulInputOf cuccaroAdder w bits numWin 1`, which sets EXACTLY two wires true: the control qubit
  `ulookup_ctrl_idx = 0` and the y-register bit-0 wire `1 + 2*w + (2*bits+1)` (bit 0 of the value
  `1`).  `initResidueBlock` places, at base `base`, the two X gates that write those two wires. -/

/-- **The counted residue-block init gate** (at base `base`): two X gates setting the shifted control
    qubit and the shifted `y=1` bit true.  Toffoli-FREE, but a REAL gate in the seq. -/
def initResidueBlock (w bits base : Nat) : Gate :=
  Gate.seq (Gate.X (base + ulookup_ctrl_idx)) (Gate.X (base + (1 + 2 * w + (2 * bits + 1))))

/-- **`initResidueBlock` is Toffoli-free** (both leaves are `X`): `tcount = 0`.  Counted HONESTLY as
    +0 Toffoli -- a real gate contributing zero T. -/
theorem tcount_initResidueBlock (w bits base : Nat) :
    Gate.tcount (initResidueBlock w bits base) = 0 := by
  unfold initResidueBlock; simp [Gate.tcount]

/-- **`initResidueBlock` writes the CLEAN residue block to `mulInputOf ... 1`.**  On any state `f`
    that is all-false on the residue block `[base, base+modNMulFootprint)` (the clean/framed block),
    `initResidueBlock` at base `base` produces, at every wire `base + j` with
    `j < modNMulFootprint w bits numWin`, exactly `mulInputOf cuccaroAdder w bits numWin 1 j`. -/
theorem initResidueBlock_writes (w bits numWin base : Nat)
    (hlen : 0 < numWin * w)
    (f : Nat -> Bool)
    (hclean : forall j, j < modNMulFootprint w bits numWin -> f (base + j) = false)
    (j : Nat) (hj : j < modNMulFootprint w bits numWin) :
    Gate.applyNat (initResidueBlock w bits base) f (base + j)
      = mulInputOf cuccaroAdder w bits numWin 1 j := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hyfit : 1 + 2 * w + (2 * bits + 1) < modNMulFootprint w bits numWin := by
    unfold modNMulFootprint; omega
  have hctrl0 : ulookup_ctrl_idx = 0 := rfl
  have hctrlfit : ulookup_ctrl_idx < modNMulFootprint w bits numWin := by
    rw [hctrl0]; unfold modNMulFootprint; omega
  -- The gate is the double update; both writes flip a clean (false) wire to true.
  have hstate : Gate.applyNat (initResidueBlock w bits base) f
      = update (update f (base + ulookup_ctrl_idx) true)
          (base + (1 + 2 * w + (2 * bits + 1))) true := by
    unfold initResidueBlock
    rw [Gate.applyNat_seq, Gate.applyNat_X, Gate.applyNat_X,
        hclean ulookup_ctrl_idx hctrlfit, update_neq _ _ _ _ (by rw [hctrl0]; omega),
        hclean (1 + 2 * w + (2 * bits + 1)) hyfit]
    simp
  rw [hstate]
  by_cases hj0 : j = ulookup_ctrl_idx
  . -- control wire: set true; mulInputOf ... 1 ctrl = true
    subst hj0
    rw [update_neq _ _ _ _ (by rw [hctrl0]; omega), update_eq]
    exact (mulInputOf_ctrl cuccaroAdder w bits numWin 1).symm
  . by_cases hjy : j = 1 + 2 * w + (2 * bits + 1)
    . -- y=1 bit-0 wire: set true; mulInputOf ... 1 at yBase = testBit 0 of 1 = true
      subst hjy
      rw [update_eq]
      unfold mulInputOf encodeReg
      rw [if_neg (by rw [hctrl0]; omega), hspan, if_pos (by omega)]
      simp
    . -- every other block wire: untouched, and mulInputOf ... 1 = false there
      rw [hctrl0] at hj0
      rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by omega), hclean j hj]
      -- mulInputOf ... 1 j = false for j != 0 (ctrl) and j != base' (y bit-0).
      unfold mulInputOf encodeReg
      rw [if_neg (by rw [hctrl0]; omega), hspan]
      by_cases hin : 1 + 2 * w + (2 * bits + 1) <= j /\ j < 1 + 2 * w + (2 * bits + 1) + numWin * w
      . -- inside the y-register but not bit 0: testBit (j - base') of 1 = false (j - base' >= 1)
        rw [if_pos hin]
        have hnz : Not (Nat.testBit 1 (j - (1 + 2 * w + (2 * bits + 1))) = true) := by
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
        cases hb : Nat.testBit 1 (j - (1 + 2 * w + (2 * bits + 1)))
        . rfl
        . exact absurd hb hnz
      . rw [if_neg hin]

/-- The dlog engine's encoded input reads `false` at every wire `>= dlogFootprint` (the ctrl is at 0
    and the `numWin_dlog*w1`-bit `|e>` register tops out exactly at `dlogFootprint`). -/
theorem dlogInput_false_above (w1 Md numWin_dlog e p : Nat)
    (hp : dlogFootprint w1 Md numWin_dlog <= p) :
    mulInputOf cuccaroAdder w1 Md numWin_dlog e p = false := by
  have hspan : cuccaroAdder.span Md = 2 * Md + 1 := rfl
  unfold mulInputOf
  rw [if_neg (by unfold dlogFootprint ulookup_ctrl_idx at *; omega)]
  exact encodeReg_high (1 + 2 * w1 + cuccaroAdder.span Md) (numWin_dlog * w1) e p
    (by unfold dlogFootprint at hp; rw [hspan]; omega)

/-! ## Section 4. The COHERENT WELD `coherentDlogResidue` (the relaid-out `Gate.seq`). -/

/-- **** THE COHERENT WELD (relaid out) **.**  ONE syntactic `Gate`:
    `dlogLoop1 ; routeAccToExp(to dlogFootprint+eBase) ; initResidueBlock(at dlogFootprint) ;
    shiftGate dlogFootprint (coherentResidueSeq ... eBase ...)`.

    Reads `|e>`, coherently produces the windowed discrete-log sum `S` in the accumulator, ROUTES `S`
    (via the PROVEN adapter) up into the SHIFTED exponent region, WRITES the residue block (the counted
    init gate), then runs the residue engine PLACED ENTIRELY ABOVE dlogLoop1's footprint (so the two
    engines no longer overlap).  `D` = dlog table; `w1`/`Md`/`numWin_dlog` = dlog params;
    `w`/`bits`/`numWin` = residue-side multiplier params; `pj`/`gp` = residue prime / base;
    `eBase`/`anc` = residue exponent base / control-ancilla (in the SHIFTED frame);
    `ainv` = per-bit modular inverse table. -/
def coherentDlogResidue (D : Nat -> Nat)
    (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc : Nat) (ainv : Nat -> Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (Gate.seq (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
        (routeAccToExp w1 Md (dlogFootprint w1 Md numWin_dlog + eBase)))
      (initResidueBlock w bits (dlogFootprint w1 Md numWin_dlog)))
    (shiftGate (dlogFootprint w1 Md numWin_dlog)
      (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv))

/-! ## Section 5. RESOURCE on the SAME object: closed-form T-count.

  Reuses the shared `Gate.tcount` (additive over `seq`), `tcount_dlogLoop1` (Milestone 3),
  `tcount_routeAccToExp` (adapter = 0), `tcount_initResidueBlock` (init = 0, honest +0 Toffoli),
  `tcount_shiftGate` (relabeling preserves the count), and a fold-count of `coherentResidueSeq`. -/

/-- **The per-prime coherent residue fold's T-count** is the fold-SUM of the per-step
    `coherentMulStep` T-counts over the `Md` exponent bits. -/
theorem tcount_coherentResidueSeq (w bits pj numWin gp Md eBase anc : Nat) (ainv : Nat -> Nat) :
    Gate.tcount (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv)
      = ((List.range Md).map (fun k =>
          Gate.tcount (coherentMulStep w bits (Mconst gp pj k % pj) (ainv k) pj numWin (eBase + k) anc))).sum := by
  show Gate.tcount (coherentResidueSeqUpto w bits pj numWin gp pj eBase anc ainv Md) = _
  unfold coherentResidueSeqUpto
  rw [FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_sum
    (fun k => coherentMulStep w bits (Mconst gp pj k % pj) (ainv k) pj numWin (eBase + k) anc)
    (List.range Md) Gate.I]
  simp [Gate.tcount]

/-- **** RESOURCE HEADLINE -- closed-form T-count of the relaid-out coherent weld **.**  On the SAME
    `coherentDlogResidue` gate whose value chain is closed in Section 6:
      tcount = tcount(dlogLoop1)  +  0 (adapter, all-CNOT SWAPs)  +  0 (init, both X)
               +  Sum_{k<Md} tcount(coherentMulStep at step k).
    The residue exponentiation runs over `Md = len(UNREDUCED S)` exponent bits -- the fold-sum has
    EXACTLY `Md` terms (one controlled modular multiply per exponent bit).  At paper params
    `Md ~ 33` bits (the length of the UNREDUCED discrete-log sum `S`), giving roughly a 40x reduction
    over the ~1280-bit direct exponentiation.  (The sharper `len(p)` reduction is a later milestone.)
    The `shiftGate` relabeling is T-invariant, so the shifted residue engine's count is unchanged.
    Symbolic formula, NOT evaluated to a literal. -/
theorem tcount_coherentDlogResidue (D : Nat -> Nat)
    (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc : Nat) (ainv : Nat -> Nat) :
    Gate.tcount (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
      = numWin_dlog * (2 * (14 * (2 ^ w1 - 1)) + Gate.tcount (cuccaroAdder.circuit Md (1 + 2 * w1)))
        + ((List.range Md).map (fun k =>
            Gate.tcount (coherentMulStep w bits (Mconst gp pj k % pj) (ainv k) pj numWin (eBase + k) anc))).sum := by
  unfold coherentDlogResidue
  show Gate.tcount (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
        + Gate.tcount (routeAccToExp w1 Md (dlogFootprint w1 Md numWin_dlog + eBase))
        + Gate.tcount (initResidueBlock w bits (dlogFootprint w1 Md numWin_dlog))
      + Gate.tcount (shiftGate (dlogFootprint w1 Md numWin_dlog)
          (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv)) = _
  rw [tcount_dlogLoop1, tcount_routeAccToExp, tcount_initResidueBlock,
      FormalRV.Arithmetic.tcount_shiftGate, tcount_coherentResidueSeq]
  omega

/-! ## Section 6. VALUE on the SAME object: the reconstruction DISCHARGED UNCONDITIONALLY.

  We prove hrecon as a THEOREM (no carried hypothesis): the state produced by
  `dlogLoop1 ; routeAccToExp ; initResidueBlock`, restricted to the shifted region
  `[dlogFootprint, ..)`, equals the residue engine's canonical initial state `residueInitState ... S`.
  The three halves are all real:

    (i)   block -- dlogLoop1 leaves it clean (WellTyped footprint frame + clean input), route AVOIDS
          it, `initResidueBlock_writes` writes it to `mulInputOf ... 1`.
    (ii)  exponent -- `routeAccToExp_at_exp` (re-based to `dlogFootprint+eBase`) deposits accumulator
          bit `k`, read as `S.testBit k` via `dlogLoop1_value` + `decodeReg_testBit`; init AVOIDS it.
    (iii) else -- dlogLoop1 clean, route/init AVOID it.
-/

/-- Abbreviation for the composed state BEFORE the shifted residue engine
    (`dlogLoop1 ; routeAccToExp ; initResidueBlock` on the encoded `|e>` input). -/
private def preResidueState (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits eBase e : Nat) : Nat -> Bool :=
  Gate.applyNat (initResidueBlock w bits (dlogFootprint w1 Md numWin_dlog))
    (Gate.applyNat (routeAccToExp w1 Md (dlogFootprint w1 Md numWin_dlog + eBase))
      (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e)))

/-- `hbelow` for the re-based adapter: every accumulator slot sits strictly below the SHIFTED exponent
    base `dlogFootprint + eBase` (the acc region is entirely inside `[0, dlogFootprint)`). -/
theorem augendIdx_lt_shifted_eBase (w1 Md numWin_dlog eBase k : Nat) (hk : k < Md) :
    cuccaroAdder.augendIdx (1 + 2 * w1) k < dlogFootprint w1 Md numWin_dlog + eBase := by
  show (1 + 2 * w1) + 2 * k + 1 < dlogFootprint w1 Md numWin_dlog + eBase
  unfold dlogFootprint; omega

/-- After `dlogLoop1 ; routeAccToExp`, the residue block `[dlogFootprint, dlogFootprint+footprint_res)`
    is CLEAN (all `false`).  dlogLoop1 fixes it (footprint frame) on the clean input; the adapter
    AVOIDS it (below the SHIFTED exponent, above the accumulator). -/
theorem preRoute_block_clean (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits numWin eBase e : Nat) (hw1 : 0 < w1)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (j : Nat) (hj : j < modNMulFootprint w bits numWin) :
    Gate.applyNat (routeAccToExp w1 Md (dlogFootprint w1 Md numWin_dlog + eBase))
      (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e))
      (dlogFootprint w1 Md numWin_dlog + j) = false := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  -- route AVOIDS dfp+j (not an accumulator slot -- those are < dfp; not a shifted exp slot -- those
  -- are >= dfp+eBase > dfp+j since j < modNMulFootprint <= eBase).
  rw [routeAccToExp_outside w1 Md (dfp + eBase)
      (fun k hk => augendIdx_lt_shifted_eBase w1 Md numWin_dlog eBase k hk) _ (dfp + j)
      (fun k hk => And.intro
        (by
          show Ne (dfp + j) ((1 + 2 * w1) + 2 * k + 1)
          have : (1 + 2 * w1) + 2 * k + 1 < dfp := by rw [hdfp]; unfold dlogFootprint; omega
          omega)
        (by show Ne (dfp + j) ((dfp + eBase) + k); omega))]
  -- dlogLoop1 fixes dfp+j (>= dfp), input reads false there.
  rw [dlogLoop1_fixes_above D w1 Md numWin_dlog (dfp + j) hw1 (by omega) _,
      dlogInput_false_above w1 Md numWin_dlog e (dfp + j) (by omega)]

/-- **THE RECONSTRUCTION -- DISCHARGED UNCONDITIONALLY.**  No carried hypothesis: the state after
    `dlogLoop1 ; routeAccToExp ; initResidueBlock` on the encoded `|e>` input, read in the SHIFTED
    frame `[dlogFootprint, ..)`, IS the residue engine's canonical initial state at the dlog sum `S`
    (`S` supplied as the decoded accumulator value, itself pinned by `dlogLoop1_value`). -/
theorem coherentDlogResidue_reconstruction (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits numWin eBase e S : Nat) (hw1 : 0 < w1)
    (hlen : 0 < numWin * w)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e)) = S) :
    (fun j => preResidueState D w1 Md numWin_dlog w bits eBase e (j + dlogFootprint w1 Md numWin_dlog))
      = residueInitState w bits numWin eBase Md S := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  set s1 := Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
    (mulInputOf cuccaroAdder w1 Md numWin_dlog e) with hs1
  set s2 := Gate.applyNat (routeAccToExp w1 Md (dfp + eBase)) s1 with hs2
  have hyfit : 1 + 2 * w + (2 * bits + 1) < modNMulFootprint w bits numWin := by
    unfold modNMulFootprint; omega
  -- s2 is clean on the whole residue block (for initResidueBlock_writes).
  have hblkclean : forall j', j' < modNMulFootprint w bits numWin -> s2 (dfp + j') = false := by
    intro j' hj'
    rw [hs2, hs1]
    exact preRoute_block_clean D w1 Md numWin_dlog w bits numWin eBase e hw1 heBase j' hj'
  funext j
  show preResidueState D w1 Md numWin_dlog w bits eBase e (j + dfp) = _
  unfold preResidueState
  rw [show j + dfp = dfp + j by omega]
  -- s3 = applyNat initResidueBlock s2, read at dfp+j.
  change Gate.applyNat (initResidueBlock w bits dfp) s2 (dfp + j) = residueInitState w bits numWin eBase Md S j
  by_cases hblk : j < modNMulFootprint w bits numWin
  . -- (i) block: init writes it to mulInputOf ... 1.
    rw [initResidueBlock_writes w bits numWin dfp hlen s2 hblkclean j hblk]
    simp only [residueInitState, if_pos hblk]
  . -- init AVOIDS dfp+j (j >= modNMulFootprint > 0 = ctrl, and > yBase = 1+2w+(2bits+1)).
    have hinit_avoid : Gate.applyNat (initResidueBlock w bits dfp) s2 (dfp + j) = s2 (dfp + j) := by
      unfold initResidueBlock
      rw [Gate.applyNat_seq, Gate.applyNat_X, Gate.applyNat_X,
          update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by unfold ulookup_ctrl_idx; omega)]
    rw [hinit_avoid]
    by_cases hexp : eBase <= j /\ j < eBase + Md
    . -- (ii) exponent: route deposits accumulator bit (j-eBase), read as S.testBit (j-eBase).
      have hlo := hexp.1
      have hhi := hexp.2
      have hk : j - eBase < Md := by omega
      have hjrw : dfp + j = (dfp + eBase) + (j - eBase) := by omega
      rw [hs2, hjrw,
          routeAccToExp_at_exp w1 Md (dfp + eBase)
            (fun k hk => augendIdx_lt_shifted_eBase w1 Md numWin_dlog eBase k hk) s1 (j - eBase) hk,
          <- decodeReg_testBit (cuccaroAdder.augendIdx (1 + 2 * w1)) Md s1 (j - eBase) hk, hS]
      simp only [residueInitState, if_neg hblk, if_pos (And.intro hlo hhi)]
    . -- (iii) else: route AVOIDS dfp+j, dlogLoop1 clean, input false.
      have hroute : s2 (dfp + j) = false := by
        rw [hs2, routeAccToExp_outside w1 Md (dfp + eBase)
            (fun k hk => augendIdx_lt_shifted_eBase w1 Md numWin_dlog eBase k hk) s1 (dfp + j)
            (fun k hk => And.intro
              (by
                show Ne (dfp + j) ((1 + 2 * w1) + 2 * k + 1)
                have : (1 + 2 * w1) + 2 * k + 1 < dfp := by rw [hdfp]; unfold dlogFootprint; omega
                omega)
              (by
                show Ne (dfp + j) ((dfp + eBase) + k)
                -- j not in [eBase, eBase+Md); either j < eBase or j >= eBase+Md.
                have hne := hexp
                omega))]
        rw [hs1, dlogLoop1_fixes_above D w1 Md numWin_dlog (dfp + j) hw1 (by omega) _,
            dlogInput_false_above w1 Md numWin_dlog e (dfp + j) (by omega)]
      rw [hroute]
      simp only [residueInitState, if_neg hblk]
      rw [if_neg (by
        intro h
        have hne := hexp
        omega)]

/-! ## Section 7. VALUE on the SAME object, UNCONDITIONAL (hrecon discharged and deleted).

  `coherentResidueSeq_decode` reads its exponent off the CONCRETE `residueInitState`.  The composed
  input to the shifted residue engine is `preResidueState`, and Section 6 PROVES
  `(fun j => preResidueState (j+dlogFootprint)) = residueInitState ... S`.  So the value theorems
  below carry NO hrecon hypothesis -- they consume `coherentDlogResidue_reconstruction` directly.
  `S` is the decoded accumulator, pinned by `dlogLoop1_value` inside the pseudo-residue theorem. -/

/-- The residue register read of the whole weld, at the SHIFTED decode positions, equals the residue
    engine's read on `residueInitState ... S`.  (Peels the `shiftGate` via `applyNat_shiftGate_at`,
    then substitutes the reconstruction; a `decodeReg_congr` down to base 0.) -/
theorem coherentDlogResidue_decode_shifted (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e S : Nat) (ainv : Nat -> Nat) (hw1 : 0 < w1)
    (hlen : 0 < numWin * w)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e)) = S) :
    decodeReg (fun i => dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)) bits
        (Gate.applyNat
          (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e))
      = decodeReg (fun i => 1 + 2 * w + (2 * bits + 1) + i) bits
          (Gate.applyNat (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv)
            (residueInitState w bits numWin eBase Md S)) := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  have hrec := coherentDlogResidue_reconstruction D w1 Md numWin_dlog w bits numWin eBase e S
    hw1 hlen heBase hS
  refine decodeReg_congr _ _ bits _ _ (fun i _ => ?_)
  -- Peel the outer shiftGate: the weld's first three seqs = preResidueState.
  show Gate.applyNat (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
      (mulInputOf cuccaroAdder w1 Md numWin_dlog e) (dfp + (1 + 2 * w + (2 * bits + 1) + i))
    = Gate.applyNat (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv)
        (residueInitState w bits numWin eBase Md S) (1 + 2 * w + (2 * bits + 1) + i)
  have hweld : Gate.applyNat (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
      (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
      = Gate.applyNat (shiftGate dfp (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv))
          (preResidueState D w1 Md numWin_dlog w bits eBase e) := by
    unfold coherentDlogResidue preResidueState
    rw [Gate.applyNat_seq, Gate.applyNat_seq, Gate.applyNat_seq]
  rw [hweld, show dfp + (1 + 2 * w + (2 * bits + 1) + i) = (1 + 2 * w + (2 * bits + 1) + i) + dfp by omega,
      FormalRV.Arithmetic.applyNat_shiftGate_at dfp
        (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv)
        (preResidueState D w1 Md numWin_dlog w bits eBase e) (1 + 2 * w + (2 * bits + 1) + i)]
  -- (fun j => preResidueState (j+dfp)) = residueInitState ... S, from the reconstruction.
  rw [hrec]

/-- **** RESIDUE READ-OUT VALUE -- UNCONDITIONAL **.**  The residue register of the composed weld (at
    the SHIFTED decode positions) decodes to `modexpProd gp pj Md S % pj` -- the per-prime PSEUDO-
    residue.  NO hrecon hypothesis: the reconstruction is discharged internally.  `S` supplied as the
    decoded accumulator (pinned by `dlogLoop1_value` in the fused value theorem). -/
theorem coherentDlogResidue_residue
    (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hpj : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (S : Nat)
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e)) = S) :
    decodeReg (fun i => dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)) bits
        (Gate.applyNat
          (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e))
      = modexpProd gp pj Md S % pj := by
  have hlen : 0 < numWin * w := by
    have : 0 < bits := by
      have : (1 : Nat) < 2 ^ bits := by omega
      exact Nat.pos_of_ne_zero (by intro h; rw [h] at this; simp at this)
    omega
  rw [coherentDlogResidue_decode_shifted D w1 Md numWin_dlog w bits pj numWin gp eBase anc e S ainv
    hw1 hlen heBase hS]
  exact coherentResidueSeq_decode w bits pj numWin gp pj Md eBase anc S ainv hw hbits hpj hpj2
    heBase hanc hinv

/-- **** PSEUDO-RESIDUE VALUE -- UNCONDITIONAL **.**  Fusing the residue read-out with the Milestone-2
    value chain: with `hclean` the dlog adder ancilla clean, the accumulator width `Md` wide enough
    (`hSlt`/`hSfit` -- no truncation), `gp` coprime to the prime `pj`, and the dlog table contract, the
    residue register of the composed weld decodes to the PSEUDO-residue
    `modexpProd g N (numWin_dlog*w1) e % pj`.  `S` is DERIVED from `dlogLoop1_value` -- NO hrecon.
    Consumes `dlogLoop1_value`, `modexpProd_modEq`, Fermat `pow_mod_sub_one`, and
    `dlog_value_heart_windowed` -- the exact chain in the module header -- on the SAME weld. -/
theorem coherentDlogResidue_value
    (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e : Nat) (ainv : Nat -> Nat)
    (g N : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1)
    (hpj : Nat.Prime pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hgp : Nat.Coprime gp pj)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (hD : forall k, k < numWin_dlog * w1 -> gp ^ (D k) % pj = Mconst g N k % pj)
    (hclean : cuccaroAdder.ancClean (mulInputOf cuccaroAdder w1 Md numWin_dlog e) Md (1 + 2 * w1))
    (hSfit : (Finset.sum (Finset.range numWin_dlog)
        (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) < 2 ^ Md) :
    decodeReg (fun i => dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)) bits
        (Gate.applyNat
          (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e))
      = modexpProd g N (numWin_dlog * w1) e % pj := by
  -- (0) S := decoded accumulator; dlogLoop1_value pins it to the windowed dlog sum mod 2^Md.
  set S := (Finset.sum (Finset.range numWin_dlog)
      (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) % 2 ^ Md with hSdef
  have hSlt : S < 2 ^ Md := by rw [hSdef]; exact Nat.mod_lt _ (by positivity)
  have hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
      (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e)) = S := by
    have hval := dlogLoop1_value cuccaroAdder D w1 Md numWin_dlog e hw1 hclean
    show decodeAccOf cuccaroAdder (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e)) (1 + 2 * w1) Md = S
    rw [hval, hSdef]
  -- (1) residue read-out: the register decodes to modexpProd gp pj Md S % pj.
  rw [coherentDlogResidue_residue D w1 Md numWin_dlog w bits pj numWin gp eBase anc e ainv hw hbits
    hw1 hpj.one_lt hpj2 heBase hanc hinv S hS]
  -- (2) modexpProd gp pj Md S % pj = gp ^ (S % 2^Md) % pj = gp ^ S % pj (S<2^Md).
  rw [modexpProd_modEq gp pj S Md, Nat.mod_eq_of_lt hSlt]
  -- (3) Fermat: gp ^ S % pj = gp ^ (S % (pj-1)) % pj.
  have hndvd : Not (Dvd.dvd pj gp) := by
    rw [Nat.coprime_comm] at hgp
    exact (Nat.Prime.coprime_iff_not_dvd hpj).mp hgp
  rw [pow_mod_sub_one pj gp S hpj hndvd]
  -- (4) rewrite S = windowed sum % 2^Md, drop the mod via hSfit; heart lands the pseudo-residue.
  rw [hSdef, Nat.mod_eq_of_lt hSfit]
  exact dlog_value_heart_windowed g N pj numWin_dlog w1 e gp D hpj hgp hD

/-! ## Section 8. Axiom audit: every headline is #verify_clean. -/

#verify_clean applyNat_routeAccToExp
#verify_clean routeAccToExp_at_exp
#verify_clean routeAccToExp_at_acc
#verify_clean routeAccToExp_outside
#verify_clean routeAccToExp_wellTyped
#verify_clean routeAccToExp_involution
#verify_clean routeAccToExp_Avoids
#verify_clean tcount_routeAccToExp
#verify_clean dlogLoop1_wellTyped
#verify_clean dlogLoop1_fixes_above
#verify_clean tcount_initResidueBlock
#verify_clean initResidueBlock_writes
#verify_clean dlogInput_false_above
#verify_clean tcount_coherentResidueSeq
#verify_clean tcount_coherentDlogResidue
#verify_clean preRoute_block_clean
#verify_clean coherentDlogResidue_reconstruction
#verify_clean coherentDlogResidue_decode_shifted
#verify_clean coherentDlogResidue_residue
#verify_clean coherentDlogResidue_value

/-! ## Section 9. Committed non-vacuity witnesses (re-checked every build).

  Concrete SHIFTED layout at `numWin_dlog = 2`, `w1 = 2`, `Md = 4`, residue params `w = 2`,
  `bits = 4`, `numWin = 2`, `eBase = 20`.  Then `dlogFootprint 2 4 2 = 1+4+9+4 = 18`, so the residue
  engine sits at wires `>= 18` (well above dlogLoop1's footprint), and the SHIFTED exponent base is
  `18 + 20 = 38`.  Exhibits a real `numWin>=2, w1>=2` shifted-layout instance. -/

/-- `dlogFootprint 2 4 2 = 18` -- the concrete footprint. -/
example : dlogFootprint 2 4 2 = 18 := by decide

/-- Concrete SHIFTED adapter routing: the shifted exponent slot `38+2` reads the OLD accumulator bit
    at `augendIdx (1+2*2) 2 = 11 < 38`. -/
example (f : Nat -> Bool) :
    Gate.applyNat (routeAccToExp 2 4 (dlogFootprint 2 4 2 + 20)) f ((dlogFootprint 2 4 2 + 20) + 2)
      = f (cuccaroAdder.augendIdx (1 + 2 * 2) 2) :=
  routeAccToExp_at_exp 2 4 (dlogFootprint 2 4 2 + 20) (by decide) f 2 (by decide)

/-- Concrete counted init at the shifted base: it is Toffoli-free (+0 T, honestly counted). -/
example : Gate.tcount (initResidueBlock 2 4 (dlogFootprint 2 4 2)) = 0 := by
  rw [tcount_initResidueBlock]

/-- Concrete init WRITES the clean shifted block to `mulInputOf ... 1` at the y-bit-0 wire
    `1+2*2+(2*4+1) = 14`: it reads `true` (bit 0 of the value 1). -/
example :
    Gate.applyNat (initResidueBlock 2 4 (dlogFootprint 2 4 2)) (fun _ => false)
        (dlogFootprint 2 4 2 + (1 + 2 * 2 + (2 * 4 + 1)))
      = mulInputOf cuccaroAdder 2 4 2 1 (1 + 2 * 2 + (2 * 4 + 1)) :=
  initResidueBlock_writes 2 4 2 (dlogFootprint 2 4 2) (by decide) (fun _ => false) (fun _ _ => rfl)
    (1 + 2 * 2 + (2 * 4 + 1)) (by decide)

/-- Concrete self-inverse of the SHIFTED adapter (numWin=2, w1=2, Md=4, shifted eBase=38). -/
example (f : Nat -> Bool) :
    Gate.applyNat (routeAccToExp 2 4 (dlogFootprint 2 4 2 + 20))
        (Gate.applyNat (routeAccToExp 2 4 (dlogFootprint 2 4 2 + 20)) f) = f :=
  routeAccToExp_involution 2 4 (dlogFootprint 2 4 2 + 20) (by decide) f

end FormalRV.CFS

#verify_clean FormalRV.CFS.routeFold_outside
#verify_clean FormalRV.CFS.routeFold_at_exp
#verify_clean FormalRV.CFS.routeFold_at_acc
#verify_clean FormalRV.CFS.grayLookupAddAtOf_cuccaro_wellTyped
#verify_clean FormalRV.CFS.grayWindowStepTOf_cuccaro_wellTyped
#verify_clean FormalRV.CFS.augendIdx_lt_shifted_eBase
