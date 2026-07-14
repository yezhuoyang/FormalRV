/-
  FormalRV.Arithmetic.Windowed.WindowedModularGrayFold -- the GENERIC modular
  windowed lookup-add fold (shared arithmetic layer).

  This is the divmod-free MODULAR analogue of the Gray-code windowed loop
  (`grayWindowedMulTOf`, WindowedGrayLookup.lean).  Where the plain fold leaves
  `(sum of Tfam k (window)) mod 2^bits` in the accumulator, this fold keeps the
  accumulator STRICTLY BELOW a modulus `M` throughout, by inserting AFTER each
  Gray-code window-step a per-window REDUCE gate `redGate` that maps a bounded
  accumulator `< 2M` back to `< M` (a bounded conditional-subtract of the
  CONSTANT `M`, NOT a divmod).

  ## What lives here (deliverable 1: the shared generic fold)

    * `modGrayWindowStepTOf A w bits Tfam redGate numWin q_start yBase j`
        = `grayWindowStepTOf A w bits (Tfam j) bits q_start yBase j ; redGate`
      -- one modular window step: the SAME Gray-code lookup-add as the plain
      loop, then the reduce gate.  `Tfam` is the PRE-REDUCED table family (each
      looked-up addend already `< M`), supplied by the caller.

    * `modGrayWindowedFoldTOf A w bits Tfam redGate numWin` -- the `seq`-fold of
      `numWin` modular window steps at the standard layout (ctrl=0; address
      `1..2w-1`; AND-anc `2..2w`; adder at `1+2w`; y-register above).

  ## The reduce contract (deliverable 2's honest core)

  `ModReduceContract A w bits numWin y M redGate` is a state-level predicate --
  it NEVER mentions how `redGate` is built, only WHAT it must do:

    for every reduced value `s < M`, every window addend `t < M`, and every
    state `g` that already satisfies `StepInv A w bits numWin y (s + t) g` with
    the pre-reduce accumulator `s + t < 2M`, the reduce gate `redGate` produces
    a state satisfying `StepInv A w bits numWin y ((s + t) % M)`.

  A BOUNDED conditional-subtract of the constant `M` (compare-with-`M` then
  conditional-subtract-`M`) realises exactly this contract on inputs `< 2M`,
  because for `x < 2M`, `x % M = if M <= x then x - M else x` -- one subtract,
  no divmod.  (The CFS instantiation discharges the contract from the reused
  `cuccaro_compareConstForwardGate` / `sqir_conditionalSubConstGate` pieces; see
  the CFS file.)

  ## The value theorem (deliverable 2)

  `modGrayStepInv_foldT` threads the invariant

      StepInv A w bits numWin y acc_n g_n   with   acc_n < M

  through EVERY window, where `acc_n` is the fully-reduced running accumulator

      acc_0 = 0,   acc_{n+1} = (acc_n + Tfam n (windowₙ(y))) % M.

  Its packaged form `modGrayStepInv_foldT_value` reads the accumulator off the
  final state and pins it to `foldReducedSum`, the left-fold of the per-window
  reduced additions.  When `M <= 2^bits` this is the honest `< M` accumulator
  the caller wanted (width `len(M)`, NOT width `len(unreduced sum)`).

  Reuse: `grayStepInv_stepT` (the Gray-code lookup-add step invariant) is
  consumed as a black box for the lookup-add leg of every window; only the
  reduce leg is new, and it is delegated to the caller's contract.  `StepInv`,
  `stepInv_init`, `decodeReg_eq_mod_of_testBit` are reused unchanged.

  This file is ASCII-only (no Unicode anywhere, including comments).  No
  sorry/admit/axiom/native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedGrayLookup
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo

/-! ## Section 1. The reduced running accumulator (classical spec). -/

/-- **The fully-reduced running accumulator.**  `foldReducedSum w M Tfam y n` is
    the left-fold of the per-window reduced additions: start at `0`, and at each
    window `k` add the reduced table entry `Tfam k (window_k(y))` and reduce mod
    `M`.  This is the value the MODULAR fold leaves in the accumulator after `n`
    windows -- the accumulator stays `< M` at every step (see
    `foldReducedSum_lt`). -/
def foldReducedSum (w M : Nat) (Tfam : Nat -> Nat -> Nat) (y : Nat) : Nat -> Nat
  | 0     => 0
  | n + 1 => (foldReducedSum w M Tfam y n + Tfam n (WindowedArith.window w y n)) % M

/-- The reduced accumulator is `< M` for a positive modulus (it is a `% M`). -/
theorem foldReducedSum_lt (w M : Nat) (Tfam : Nat -> Nat -> Nat) (y : Nat) (hM : 0 < M) :
    forall n, foldReducedSum w M Tfam y n < M
  | 0 => hM
  | _ + 1 => Nat.mod_lt _ hM

/-- **The reduce-per-window fold collapses to one `% M` of the flat sum.**  When the
    table family is the PRE-REDUCED table `fun k v => T k v % M`, the left-fold of
    reduced additions equals `(Sum_{k<n} T k (window_k(y))) % M`.  This is the
    telescoping fact that lets the reduced accumulator feed a single-`% M` value
    lemma (e.g. Fermat / `dlog_value_heart_windowed`) DIRECTLY -- no divmod.  Proof:
    induction; the successor step is `Nat.add_mod` collapsing the inner and outer
    reductions. -/
theorem foldReducedSum_reducedTable_eq_sum_mod (w M : Nat) (T : Nat -> Nat -> Nat)
    (y : Nat) :
    forall n, foldReducedSum w M (fun k v => T k v % M) y n
      = (Finset.sum (Finset.range n) (fun k => T k (WindowedArith.window w y k))) % M
  | 0 => by simp [foldReducedSum]
  | n + 1 => by
      rw [show foldReducedSum w M (fun k v => T k v % M) y (n + 1)
            = (foldReducedSum w M (fun k v => T k v % M) y n
                + T n (WindowedArith.window w y n) % M) % M from rfl,
          foldReducedSum_reducedTable_eq_sum_mod w M T y n, Finset.sum_range_succ]
      -- Goal: (sum % M + t % M) % M = (sum + t) % M.  Both sides = (sum + t) % M by Nat.add_mod.
      rw [Nat.add_mod
            ((Finset.sum (Finset.range n) (fun k => T k (WindowedArith.window w y k))) % M)
            (T n (WindowedArith.window w y n) % M) M,
          Nat.mod_mod_of_dvd _ (dvd_refl M), Nat.mod_mod_of_dvd _ (dvd_refl M),
          <- Nat.add_mod]

/-! ## Section 2. The modular window step and fold (deliverable 1). -/

/-- **One modular Gray-code window step.**  The SAME Gray-code lookup-add as the
    plain loop's `grayWindowStepTOf` (at the standard layout), then the per-window
    reduce gate `redGate`.  `Tfam` is the PRE-REDUCED table family (each looked-up
    addend already `< M`), so after the lookup-add the accumulator is `< 2M` and
    `redGate` -- a bounded conditional-subtract of the constant `M` -- pulls it
    back `< M`. -/
def modGrayWindowStepTOf (A : Adder) (w bits : Nat) (Tfam : Nat -> Nat -> Nat)
    (redGate : Gate) (j : Nat) : Gate :=
  Gate.seq
    (grayWindowStepTOf A w bits (Tfam j) bits (1 + 2 * w) (1 + 2 * w + A.span bits) j)
    redGate

/-- **The generic modular windowed lookup-add fold.**  A `seq`-fold of `numWin`
    modular window steps at the standard layout.  Reduces PER WINDOW (divmod-free),
    keeping the accumulator `< M` throughout (see `modGrayStepInv_foldT`). -/
def modGrayWindowedFoldTOf (A : Adder) (w bits : Nat) (Tfam : Nat -> Nat -> Nat)
    (redGate : Gate) (numWin : Nat) : Gate :=
  (List.range numWin).foldl
    (fun g j => Gate.seq g (modGrayWindowStepTOf A w bits Tfam redGate j)) Gate.I

/-! ## Section 3. The reduce contract (state-level; delegated to the caller).

  `ModReduceContract` says only WHAT `redGate` must achieve, never HOW.  It is the
  precise obligation a bounded conditional-subtract of the constant `M` satisfies
  on inputs `< 2M`: given a state carrying `StepInv ... (s + t)` with the pre-
  reduce accumulator `s + t < 2 M`, it produces a state carrying
  `StepInv ... ((s + t) % M)`.  The `StepInv`-in / `StepInv`-out packaging means
  the contract simultaneously (a) reduces the accumulator mod `M` and (b) restores
  the frame / addend / ancilla cleanliness the next window needs. -/

/-- **The per-window reduce contract** (state-level).  For every reduced `s < M`,
    window addend `t < M`, and state `g` carrying `StepInv A w bits numWin y (s+t) g`
    with `s + t < 2 M`, the reduce gate `redGate` yields a state carrying
    `StepInv A w bits numWin y ((s+t) % M)`.  Divmod-free: realised by a bounded
    conditional-subtract of the constant `M`. -/
def ModReduceContract (A : Adder) (w bits numWin y M : Nat) (redGate : Gate) : Prop :=
  forall (s t : Nat) (g : Nat -> Bool),
    s < M -> t < M -> StepInv A w bits numWin y (s + t) g ->
    StepInv A w bits numWin y ((s + t) % M) (Gate.applyNat redGate g)

/-! ## Section 4. The modular fold value theorem (deliverable 2).

  The heart: the `< M` invariant threaded through EVERY window.  We track the
  fully-reduced running accumulator `foldReducedSum w M Tfam y n` and prove, by
  induction on `n`, that after `n` modular window steps the state carries
  `StepInv ... (foldReducedSum ... n)` -- so the accumulator decodes to that
  reduced value (which is `< M` for `0 < M`).

  Per step: the Gray-code lookup-add advances the (reduced) accumulator `acc_n`
  to `acc_n + Tfam n (window_n(y))` (via `grayStepInv_stepT`, reused), which is
  `< 2M` since both summands are `< M`; then the reduce contract pulls it back to
  `(acc_n + Tfam n (window_n(y))) % M = foldReducedSum ... (n+1)`. -/

/-- **HEADLINE (deliverable 2) -- the `< M` value invariant through the fold.**
    Running the first `n` modular window steps (`n <= numWin`) on the encoded
    input establishes `StepInv` at the fully-reduced accumulator
    `foldReducedSum w M Tfam y n`, which stays `< M` at every window.  The reduce
    contract `hred` (a bounded conditional-subtract of the constant `M`) is the
    ONLY new ingredient; the lookup-add leg reuses `grayStepInv_stepT`. -/
theorem modGrayStepInv_foldT (A : Adder) (w bits : Nat) (Tfam : Nat -> Nat -> Nat)
    (redGate : Gate) (numWin y M : Nat) (hw : 0 < w) (hM : 0 < M)
    (hTfam : forall k, k < numWin -> Tfam k (WindowedArith.window w y k) < M)
    (hred : ModReduceContract A w bits numWin y M redGate)
    (hclean : A.ancClean (mulInputOf A w bits numWin y) bits (1 + 2 * w)) :
    forall n, n <= numWin ->
      StepInv A w bits numWin y (foldReducedSum w M Tfam y n)
        (Gate.applyNat (modGrayWindowedFoldTOf A w bits Tfam redGate n)
          (mulInputOf A w bits numWin y)) := by
  intro n
  induction n with
  | zero =>
    intro _
    show StepInv A w bits numWin y 0
      (Gate.applyNat Gate.I (mulInputOf A w bits numWin y))
    rw [Gate.applyNat_I]
    exact stepInv_init A w bits numWin y hclean
  | succ n ih =>
    intro hn
    have hnwin : n < numWin := by omega
    -- Split the (n+1)-fold into the n-fold followed by the modular step at n.
    have hsplit : modGrayWindowedFoldTOf A w bits Tfam redGate (n + 1)
        = Gate.seq (modGrayWindowedFoldTOf A w bits Tfam redGate n)
            (modGrayWindowStepTOf A w bits Tfam redGate n) := by
      unfold modGrayWindowedFoldTOf
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit, Gate.applyNat_seq]
    -- After the n-fold: StepInv at the reduced accumulator acc_n := foldReducedSum ... n.
    have hstep_n := ih (by omega)
    set gn : Nat -> Bool :=
      Gate.applyNat (modGrayWindowedFoldTOf A w bits Tfam redGate n)
        (mulInputOf A w bits numWin y) with hgndef
    set accn : Nat := foldReducedSum w M Tfam y n with haccn
    have haccn_lt : accn < M := foldReducedSum_lt w M Tfam y hM n
    -- The Gray-code lookup-add advances accn to accn + Tfam n (window n y).
    have hgray := grayStepInv_stepT A w bits (Tfam n) numWin y hw n hnwin accn gn hstep_n
    -- Feed the reduce contract: accn < M, addend < M, sum < 2M, get (sum) % M.
    have haddend_lt : Tfam n (WindowedArith.window w y n) < M := hTfam n hnwin
    have hreduced := hred accn (Tfam n (WindowedArith.window w y n))
      (Gate.applyNat
        (grayWindowStepTOf A w bits (Tfam n) bits (1 + 2 * w) (1 + 2 * w + A.span bits) n)
        gn)
      haccn_lt haddend_lt hgray
    -- Repackage: modGrayWindowStepTOf n = grayWindowStepTOf ; redGate; final acc value.
    show StepInv A w bits numWin y (foldReducedSum w M Tfam y (n + 1))
      (Gate.applyNat (modGrayWindowStepTOf A w bits Tfam redGate n) gn)
    unfold modGrayWindowStepTOf
    rw [Gate.applyNat_seq]
    show StepInv A w bits numWin y (foldReducedSum w M Tfam y (n + 1))
      (Gate.applyNat redGate
        (Gate.applyNat
          (grayWindowStepTOf A w bits (Tfam n) bits (1 + 2 * w) (1 + 2 * w + A.span bits) n)
          gn))
    have hfr : foldReducedSum w M Tfam y (n + 1)
        = (accn + Tfam n (WindowedArith.window w y n)) % M := by
      rw [haccn]; rfl
    rw [hfr]
    exact hreduced

/-- **Packaged value read-out.**  The accumulator register of the full modular
    fold decodes to the fully-reduced sum `foldReducedSum w M Tfam y numWin`.
    Since `foldReducedSum ... < M`, when `M <= 2^bits` this is the honest `< M`
    accumulator (width `len(M)`), pinned WITHOUT a divmod. -/
theorem modGrayWindowedFoldTOf_value (A : Adder) (w bits : Nat) (Tfam : Nat -> Nat -> Nat)
    (redGate : Gate) (numWin y M : Nat) (hw : 0 < w) (hM : 0 < M)
    (hMfit : M <= 2 ^ bits)
    (hTfam : forall k, k < numWin -> Tfam k (WindowedArith.window w y k) < M)
    (hred : ModReduceContract A w bits numWin y M redGate)
    (hclean : A.ancClean (mulInputOf A w bits numWin y) bits (1 + 2 * w)) :
    decodeAccOf A (Gate.applyNat (modGrayWindowedFoldTOf A w bits Tfam redGate numWin)
        (mulInputOf A w bits numWin y)) (1 + 2 * w) bits
      = foldReducedSum w M Tfam y numWin := by
  have hinv := modGrayStepInv_foldT A w bits Tfam redGate numWin y M hw hM hTfam hred hclean
    numWin (le_refl numWin)
  have hV := hinv.2.2.2
  have hlt : foldReducedSum w M Tfam y numWin < M := foldReducedSum_lt w M Tfam y hM numWin
  show decodeReg (A.augendIdx (1 + 2 * w)) bits _ = _
  rw [hV, Nat.mod_eq_of_lt (by omega : foldReducedSum w M Tfam y numWin < 2 ^ bits)]

/-! ## Section 5. Resource: T-count of the generic modular fold.

  The per-window cost is the Gray-code lookup-add cost PLUS the reduce gate's
  cost (NO free reduction): `numWin` identical steps.  `tcount_grayWindowStepTOf`
  gives the lookup-add leg (Tfam-independent); the reduce leg adds
  `tcount redGate` uniformly. -/

/-- **Per-step T-count** = Gray-code lookup-add leg + reduce leg (no free
    reduction).  Tfam-independent (the table only changes which word-CNOTs fire
    at the T-free leaves). -/
theorem tcount_modGrayWindowStepTOf (A : Adder) (w bits : Nat) (Tfam : Nat -> Nat -> Nat)
    (redGate : Gate) (j : Nat) :
    tcount (modGrayWindowStepTOf A w bits Tfam redGate j)
      = 2 * (14 * (2 ^ w - 1)) + tcount (A.circuit bits (1 + 2 * w)) + tcount redGate := by
  unfold modGrayWindowStepTOf
  rw [show tcount (Gate.seq _ redGate)
        = tcount (grayWindowStepTOf A w bits (Tfam j) bits (1 + 2 * w)
            (1 + 2 * w + A.span bits) j) + tcount redGate from rfl,
      tcount_grayWindowStepTOf]

/-- **HEADLINE (deliverable 4 shape) -- generic modular-fold T-count, reduction
    INCLUDED.**  `numWin` identical modular window steps, EACH including its
    per-window reduce gate: `numWin * (Gray lookup-add + adder + reduce)`.  The
    per-window reduction is charged HONESTLY (not free). -/
theorem tcount_modGrayWindowedFoldTOf (A : Adder) (w bits : Nat) (Tfam : Nat -> Nat -> Nat)
    (redGate : Gate) (numWin : Nat) :
    tcount (modGrayWindowedFoldTOf A w bits Tfam redGate numWin)
      = numWin * (2 * (14 * (2 ^ w - 1)) + tcount (A.circuit bits (1 + 2 * w))
          + tcount redGate) := by
  unfold modGrayWindowedFoldTOf
  rw [tcount_foldl_seq_const
        (fun j => modGrayWindowStepTOf A w bits Tfam redGate j) _
        (fun j => tcount_modGrayWindowStepTOf A w bits Tfam redGate j)]
  simp [tcount, List.length_range]

/-! ## Section 6. Axiom audit. -/

#verify_clean foldReducedSum_lt
#verify_clean foldReducedSum_reducedTable_eq_sum_mod
#verify_clean modGrayStepInv_foldT
#verify_clean modGrayWindowedFoldTOf_value
#verify_clean tcount_modGrayWindowStepTOf
#verify_clean tcount_modGrayWindowedFoldTOf

end FormalRV.Shor.WindowedCircuit
