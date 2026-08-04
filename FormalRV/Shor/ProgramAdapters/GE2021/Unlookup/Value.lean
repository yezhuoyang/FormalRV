import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WriteSet
import FormalRV.Contract.Instances.CircIR
import FormalRV.Verifier.ProofGate

/-!
# `powerProduct`'s value — the specification, VALIDATED before it is proved

`ppBody` (`Unlookup/Bodies.lean:45`) is the frozen `powerProduct` gadget, `rfl`-anchored to the
library by `ppBody_is_library` (`:87`).  Everything the repo says about it is cost
(`ppBody_toff`), footprint (`ppBody_confinedIn`), write-set (`ppBody_writesAbove`) or channel
SHAPE.  **Nothing says what it computes.**

That absence is load-bearing.  Every measured-release coherence theorem's residual hypothesis —
`measBitUncompute_perfect`'s `hbit`, `measWordUncompute_perfect`'s `hword`,
`measANDUncompute_perfect`'s `hAND`, `SweepDeferral`'s `hword` — is the SAME statement:

    pp[S + 2^i] = pp[S] ∧ addr[i]

i.e. exactly this gadget's value invariant.  So this is not one obligation among several; it is the
single load-bearing obligation of the whole release column.

## ⚠ Why this module leads with `#guard`s

The only prior statement of what `powerProduct` computes was its `doc :=` field
(`GidneyPrograms.lean:400`), which is **printer metadata** — consumed by `Circ.pretty`
(`GateLang.lean:551`) and by nothing else.  A specification that has never been executed against the
circuit is a conjecture, and this repo's standing rule is to validate core objects numerically
BEFORE building proof on them.

So §2 executes the spec against `Circ.applyNat` of the frozen body, exhaustively.  The body is
`X`/`CX`/`CCX`/`seq`/`forRange` only, so `applyNat` sees all of it — no `denote`, no density rail.

★ Exhaustive agreement at `k = 1, 2, 3` (all `2^k` addresses × all `2^k` entries), plus the frame,
was verified out of tree; the in-repo guards below keep `k ≤ 2` exhaustive and `k = 3` at
discriminating addresses so the build cost stays small.
-/

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies

set_option autoImplicit false

/-! ## §1. THE SPECIFICATION

`pp[S]` is the AND of the address bits that `S` selects — the "power product" of the paper's name.
`S = 0` selects nothing, so `pp[0] = 1` (the empty product), which is what the leading `X ppBase`
writes. -/

/-- **THE SPEC.**  Entry `S` of the power-product register is the conjunction of the address bits
selected by the set bits of `S`. -/
def ppSpec (k : Nat) (addr : Nat → Bool) (S : Nat) : Bool :=
  (List.range k).all (fun i => !S.testBit i || addr i)

/-- ★ The empty product is `1` — `S = 0` selects no address bit. -/
theorem ppSpec_zero (k : Nat) (addr : Nat → Bool) : ppSpec k addr 0 = true := by
  simp [ppSpec]

/-- ★★ `S = 2^j` selects exactly address bit `j`, so the entry is that bit. -/
theorem ppSpec_pow (k j : Nat) (hj : j < k) (addr : Nat → Bool) :
    ppSpec k addr (2 ^ j) = addr j := by
  unfold ppSpec
  cases haj : addr j with
  | true =>
      refine List.all_eq_true.mpr ?_
      intro i _
      by_cases hij : j = i
      · subst hij; simp [haj]
      · simp [Nat.testBit_two_pow, hij]
  | false =>
      refine Bool.eq_false_iff.mpr (fun hc => ?_)
      have h := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
      simp [Nat.testBit_two_pow, haj] at h

/-! ## §2. ★★★ THE VALIDATION — the spec, executed against the frozen circuit

Layout for the harness: address on `[0, k)`, power products on `[16, 16 + 2^k)`.  Disjoint for every
`k ≤ 4`, which is what the value statement's disjointness hypothesis will demand. -/

/-- Harness input: address bits read off `a`, power-product register clean. -/
def probeIn (a : Nat) : Nat → Bool := fun w => if w < 16 then a.testBit w else false

/-- The frozen body, run at the harness layout. -/
def probeOut (k a : Nat) : Nat → Bool :=
  Circ.applyNat [] (ppBody (.lit k) (.lit 0) (.lit 16)) (probeIn a)

/-- Every power-product entry agrees with the spec, at every address, at width `k`. -/
def valueAgrees (k : Nat) : Bool :=
  (List.range (2 ^ k)).all (fun a =>
    (List.range (2 ^ k)).map (fun S => probeOut k a (16 + S))
      == (List.range (2 ^ k)).map (fun S => ppSpec k (fun i => probeIn a i) S))

/-- The address register is untouched. -/
def frameAgrees (k : Nat) : Bool :=
  (List.range (2 ^ k)).all (fun a =>
    (List.range k).all (fun i => probeOut k a i == probeIn a i))

-- ★★★ THE SPEC IS THE CIRCUIT'S ACTION — exhaustive at k = 1, 2.
#guard valueAgrees 1
#guard valueAgrees 2
#guard frameAgrees 1
#guard frameAgrees 2

-- ★★★ …and at k = 3, at DISCRIMINATING addresses: 1 = {bit0}, 2 = {bit1}, 5 = {bit0,bit2}.
#guard (List.range 8).map (fun S => probeOut 3 1 (16 + S))
         == (List.range 8).map (fun S => ppSpec 3 (fun i => probeIn 1 i) S)
#guard (List.range 8).map (fun S => probeOut 3 2 (16 + S))
         == (List.range 8).map (fun S => ppSpec 3 (fun i => probeIn 2 i) S)
#guard (List.range 8).map (fun S => probeOut 3 5 (16 + S))
         == (List.range 8).map (fun S => ppSpec 3 (fun i => probeIn 5 i) S)

-- ⚠★★★ NEGATIVE CONTROLS — the agreement above must not be an artefact of the spec being
-- constant-true, nor of the register being all-true.  Both are refuted:
#guard !((List.range 8).map (fun S => ppSpec 3 (fun i => probeIn 5 i) S)).all id
#guard (List.range 8).map (fun S => probeOut 3 5 (16 + S))
         == [true, true, false, false, true, true, false, false]
-- ⚠ …and the spec DISTINGUISHES addresses — a spec that ignored its input would pass §2 vacuously.
#guard (List.range 4).map (fun S => ppSpec 2 (fun i => probeIn 1 i) S)
         != (List.range 4).map (fun S => ppSpec 2 (fun i => probeIn 2 i) S)

/-! ## §3. WHAT THE VALIDATION ESTABLISHED, AND WHAT IT DID NOT

★ **Established:** the spec in §1 is the frozen circuit's actual action, exhaustively at `k ≤ 3`, and
the circuit frames the address register.  The `doc :=` field was right — but it is now checked rather
than asserted, which is the difference between a conjecture and a validated target.

⚠ **NOT established:** anything at ∀ `k`.  §2 is `#guard` — an `unsafe evalExpr` at concrete
parameters — and this repo's rule is that `#guard` is evidence, never proof.  The ∀-`k` theorem is
the next increment; it is a nested induction (outer loop over `i`, inner fold over `S`) whose
non-interference step is that for `S, S' < 2^i` we have `S + 2^i > S'`, so no inner write is ever an
inner read.

⚠ **A footprint observation worth recording.**  `X ppBase` and `CX addrBase (ppBase+1)` fire
UNCONDITIONALLY, outside the outer loop (`GidneyPrograms.lean:402`).  At `k = 0` the loop is empty,
so the gadget still writes `pp[1]` and READS `addrBase` — both outside a `k = 0` footprint, where the
address register is nominally empty.  The value statement over `S < 2^k` is unaffected (at `k = 0`
that is only `S = 0`), so this is a footprint question, not a value one — but
`Gidney2025Vocab.lean:223` instantiates the split halves at `n/2` with no `n ≥ 2` guard, so whether
`k = 0` is reachable is worth settling separately. -/

/-! ## §5. ★★★★★ THE MATHEMATICAL CORE — `pp[S + 2^i] = pp[S] ∧ addr[i]`

This is the step the whole gadget exists to perform, and it is a fact about `Nat.testBit`, not about
circuits: adding `2^i` to an `S` below `2^i` sets bit `i` and disturbs nothing else, so the spec's
conjunction gains exactly the factor `addr i`.

★ It is ALSO, verbatim, the residual hypothesis of the entire release column —
`measBitUncompute_perfect`'s `hbit`, `measANDUncompute_perfect`'s `hAND`,
`measWordUncompute_perfect`'s `hword`.  Proving it here at ∀ `k` is what makes those theorems
applicable to the shipped gadget rather than merely stated about it.

★ Reuse: three Lean-core `testBit` lemmas do all the work — no bit-arithmetic is re-derived. -/

/-- ★★ The bit pattern of `S + 2^i` for `S < 2^i`: bit `i` is set, every other bit is `S`'s. -/
theorem testBit_add_two_pow_of_lt (i S : Nat) (hS : S < 2 ^ i) (j : Nat) :
    (S + 2 ^ i).testBit j = (if j = i then true else S.testBit j) := by
  have hSi : S.testBit i = false := Nat.testBit_lt_two_pow hS
  rw [Nat.add_comm S (2 ^ i)]
  rcases Nat.lt_trichotomy j i with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h S, if_neg (by omega)]
  · subst h; rw [Nat.testBit_two_pow_add_eq S j, hSi, if_pos rfl]; rfl
  · have hup : 2 ^ i + S < 2 ^ j := by
      have h1 : 2 ^ i + S < 2 ^ i * 2 := by omega
      have h2 : 2 ^ i * 2 = 2 ^ (i + 1) := by rw [pow_succ]
      have h3 : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.testBit_lt_two_pow hup, Nat.testBit_lt_two_pow (by omega : S < 2 ^ j),
      if_neg (by omega)]

/-- **★★★★★ THE DOUBLING STEP.**  Entry `S + 2^i` of the power-product register is entry `S`
conjoined with address bit `i` — the gadget's whole purpose, as a statement about the spec. -/
theorem ppSpec_add_two_pow (k i S : Nat) (hi : i < k) (hS : S < 2 ^ i) (addr : Nat → Bool) :
    ppSpec k addr (S + 2 ^ i) = (ppSpec k addr S && addr i) := by
  have hSi : S.testBit i = false := Nat.testBit_lt_two_pow hS
  have hbit := testBit_add_two_pow_of_lt i S hS
  cases hai : addr i with
  | true =>
      have hfun : (fun j => !(S + 2 ^ i).testBit j || addr j)
                = (fun j => !S.testBit j || addr j) := by
        funext j
        rw [hbit j]
        by_cases hj : j = i
        · subst hj; simp [hSi, hai]
        · simp [hj]
      simp only [ppSpec, hfun, hai, Bool.and_true]
  | false =>
      simp only [ppSpec, hai, Bool.and_false]
      refine Bool.eq_false_iff.mpr (fun hc => ?_)
      have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
      rw [hbit i, if_pos rfl, hai] at h
      simp at h

/-- ⚠★★ NEGATIVE CONTROL: the hypothesis `S < 2^i` is load-bearing.  Without it the step is FALSE —
at `i = 0, S = 1` the left side reads entry `2`, which involves address bit 1 and has nothing to do
with entry `1` conjoined with bit `0`. -/
theorem ppSpec_add_two_pow_needs_bound :
    ppSpec 2 (fun j => decide (j = 1)) (1 + 2 ^ 0)
      ≠ (ppSpec 2 (fun j => decide (j = 1)) 1 && (fun j => decide (j = 1)) 0) := by
  have hl : ppSpec 2 (fun j => decide (j = 1)) (1 + 2 ^ 0) = true := rfl
  have hr : (ppSpec 2 (fun j => decide (j = 1)) 1 && (fun j => decide (j = 1)) 0) = false := rfl
  rw [hl, hr]
  simp

/-! ## §4. ★★★★ THE FRAME — the address register is untouched, at ∀ `k`

Half of what §2 validated is the frame: `powerProduct` reads the address register on every gate but
never drives it.  That half needs NO new induction — it is already proved generically, and the whole
job here is to compose four existing results:

  `ppBody_writesAbove`                  (`Unlookup/WriteSet.lean:93`)   — ∀ k, ∀ GExpr args
  `notMem_writeWires_of_writesAbove`    (`Contract/Instances/CircSyntax.lean:343`)
  `denote_frame_qubit_of_writeWires`    (`Contract/Instances/CircIR.lean:682`)  — loop arms already
                                         discharged by `foldl_invariant_mem`
  `denote_eq_applyNat`                  (`Contract/Instances/CircIR.lean:848`)

★ The middle one is the load-bearing reuse: it is the TARGET-only frame, which says a wire the
circuit never DRIVES keeps its value *even though the circuit reads it*.  `denote_frame` cannot say
that — a control is in `Circ.wires` — and `powerProduct` controls on every address wire, so the
ordinary frame would have been useless here. -/

/-- ★ The body is classical-register-free, so `denote` and `applyNat` agree on it. -/
theorem ppBody_classicalFree (kE addrBaseE ppBaseE : GExpr) :
    (ppBody kE addrBaseE ppBaseE).classicalFree = true := rfl

/-- **★★★★ NOTHING BELOW `ppBase` MOVES.**  At every width, every layout, every input — so in
particular the address register is preserved whenever it sits below the power-product block, which
is the disjointness the value theorem will assume anyway. -/
theorem ppBody_frame_below (env : VarEnv) (k addrBase ppBase : Nat) (f : Nat → Bool) (p : Nat)
    (hp : p < ppBase) :
    Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) f p = f p := by
  have hwa := FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.ppBody_writesAbove
    env [] (.lit k) (.lit addrBase) (.lit ppBase) (by simp [GExpr.freeVars]) (by simp [GExpr.freeVars])
  have hnm := FormalRV.Contract.CircIR.notMem_writeWires_of_writesAbove
    env [] ppBase (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) p hwa hp
  have hden := FormalRV.Contract.CircIR.denote_frame_qubit_of_writeWires
    (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) env [] (f, fun _ => false) p hnm
  rw [FormalRV.Contract.CircIR.denote_eq_applyNat _ (ppBody_classicalFree _ _ _)
    env (f, fun _ => false)] at hden
  exact hden

/-- **★★★★ THE ADDRESS REGISTER IS PRESERVED**, in the form the release column's `hbit` will need:
under the disjointness `addrBase + k ≤ ppBase`, every address wire ends as it began. -/
theorem ppBody_preserves_address (env : VarEnv) (k addrBase ppBase : Nat) (f : Nat → Bool)
    (hdisj : addrBase + k ≤ ppBase) (i : Nat) (hi : i < k) :
    Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) f (addrBase + i)
      = f (addrBase + i) :=
  ppBody_frame_below env k addrBase ppBase f (addrBase + i) (by omega)

-- ⚠★★ NEGATIVE CONTROL: the bound is SHARP.  `ppBase` itself IS driven — the leading `X` sets it
-- from a clean register — so §4 is not a vacuous "nothing is ever written", and it stops exactly
-- where it claims to.
#guard probeOut 2 0 16 == true
#guard probeOut 3 0 16 == true
-- ⚠ …and something strictly below `ppBase` that the gadget READS (address wire 0) is genuinely
-- unchanged, which is the content §4 adds over an ordinary `Circ.wires` frame.
#guard probeOut 2 1 0 == true
#guard probeOut 2 2 1 == true

/-! ## §6. ★★★★★ THE INNER AND-CASCADE, at ∀ width

`ppInner` is `for S in [1, 2^i): CCX (ppBase+S) (addrBase+i) (ppBase+S+2^i)`.  It writes the band
`{ppBase + S + 2^i : 1 ≤ S < 2^i}` and reads `ppBase+S` and `addrBase+i`, both of which lie strictly
BELOW that band.  So no write is ever a subsequent read, and each target ends XORed with the AND of
two ORIGINAL values.

★ That non-interference is the whole content, and it is pure index arithmetic:
`ppBase + S < ppBase + 2^i < ppBase + S' + 2^i` for `S, S' < 2^i`, and `addrBase + i < ppBase`.

★ Proved through `applyNat_forRange_invariant_idx` — the indexed rule the reversible rail was
missing.  The invariant genuinely depends on the iteration count (after `m` steps only the first `m`
band entries are written), so none of the pre-existing uniform loop rules could carry it. -/

theorem ppInner_effect (env : VarEnv) (iv addrBase ppBase : Nat)
    (hiv : (GExpr.var "i").eval env = iv)
    (hlt : addrBase + iv < ppBase)
    (f : Nat → Bool) :
    (∀ S, 1 ≤ S → S < 2 ^ iv →
        Circ.applyNat env (ppInner (.lit addrBase) (.lit ppBase)) f (ppBase + S + 2 ^ iv)
          = xor (f (ppBase + S + 2 ^ iv)) (f (ppBase + S) && f (addrBase + iv)))
      ∧ (∀ p, (∀ S, 1 ≤ S → S < 2 ^ iv → p ≠ ppBase + S + 2 ^ iv) →
        Circ.applyNat env (ppInner (.lit addrBase) (.lit ppBase)) f p = f p) := by
  have hivS : ∀ x : Nat, (GExpr.var "i").eval (("S", x) :: env) = iv := fun _ => hiv
  have hhi : (GExpr.pow (.lit 2) (.var "i")).eval env = 2 ^ iv := by
    show 2 ^ ((GExpr.var "i").eval env) = _
    rw [hiv]
  have hb1 : (GExpr.lit 1).eval env = 1 := rfl
  -- ★ one CCX cell, with every index expression evaluated once and for all
  have hcell : ∀ (x : Nat) (g : Nat → Bool),
      Circ.applyNat (("S", x) :: env)
        (Circ.CCX (.add (.lit ppBase) (.var "S")) (.add (.lit addrBase) (.var "i"))
          (.add (.add (.lit ppBase) (.var "S")) (.pow (.lit 2) (.var "i")))) g
        = setBit g (ppBase + x + 2 ^ iv)
            (xor (g (ppBase + x + 2 ^ iv)) (g (ppBase + x) && g (addrBase + iv))) := by
    intro x g
    show setBit g ((ppBase + x) + 2 ^ ((GExpr.var "i").eval (("S", x) :: env)))
        (xor (g ((ppBase + x) + 2 ^ ((GExpr.var "i").eval (("S", x) :: env))))
          (g (ppBase + x) && g (addrBase + (GExpr.var "i").eval (("S", x) :: env)))) = _
    rw [hivS x]
  have key := FormalRV.Contract.CircIR.applyNat_forRange_invariant_idx env "S" (.lit 1)
    (.pow (.lit 2) (.var "i"))
    (Circ.CCX (.add (.lit ppBase) (.var "S")) (.add (.lit addrBase) (.var "i"))
      (.add (.add (.lit ppBase) (.var "S")) (.pow (.lit 2) (.var "i"))))
    (fun m g =>
      (∀ S, 1 ≤ S → S < 1 + m →
          g (ppBase + S + 2 ^ iv)
            = xor (f (ppBase + S + 2 ^ iv)) (f (ppBase + S) && f (addrBase + iv)))
        ∧ (∀ p, (∀ S, 1 ≤ S → S < 1 + m → p ≠ ppBase + S + 2 ^ iv) → g p = f p))
    ?step f ?base
  case base => exact ⟨fun S h1 h2 => by omega, fun _ _ => rfl⟩
  case step =>
    intro g m hm hg
    rw [hhi, hb1] at hm
    have hmlt : 1 + m < 2 ^ iv := by omega
    -- the three wires this step touches, all still at their ORIGINAL values
    have hread : g (ppBase + (1 + m)) = f (ppBase + (1 + m)) :=
      hg.2 _ (fun S _ h2 => by omega)
    have haddr : g (addrBase + iv) = f (addrBase + iv) :=
      hg.2 _ (fun S _ _ => by omega)
    have htgt : g (ppBase + (1 + m) + 2 ^ iv) = f (ppBase + (1 + m) + 2 ^ iv) :=
      hg.2 _ (fun S _ h2 => by omega)
    rw [hb1, hcell (1 + m) g]
    refine ⟨fun S h1 h2 => ?_, fun p hp => ?_⟩
    · show (if ppBase + S + 2 ^ iv = ppBase + (1 + m) + 2 ^ iv then _ else g _) = _
      rcases Nat.lt_or_ge S (1 + m) with hS | hS
      · rw [if_neg (by omega)]
        exact hg.1 S h1 hS
      · have hSe : S = 1 + m := by omega
        subst hSe
        rw [if_pos rfl, htgt, hread, haddr]
    · show (if p = ppBase + (1 + m) + 2 ^ iv then _ else g p) = _
      rw [if_neg (hp (1 + m) (by omega) (by omega))]
      exact hg.2 p (fun S h1 h2 => hp S h1 (by omega))
  rw [hhi] at key
  show (∀ S, 1 ≤ S → S < 2 ^ iv → _) ∧ _
  have hidx : 2 ^ iv - (GExpr.lit 1).eval env = 2 ^ iv - 1 := rfl
  rw [hidx] at key
  have hfix : 1 + (2 ^ iv - 1) = 2 ^ iv := by
    have : 0 < 2 ^ iv := pow_pos (by omega) iv
    omega
  rw [hfix] at key
  exact key

/-! ## §7. ★★★★★ THE OUTER LOOP — the doubling invariant

After `t` outer iterations the register is correct below `2^(1+t)` and still clean above it.  Each
iteration doubles the correct prefix: the free `CX` writes entry `2^i` (the `S = 0` case of the AND
step, which needs no Toffoli because `pp[0] = 1`), and `ppInner` fills `2^i < S < 2^(i+1)`.

★ This invariant is genuinely index-dependent, which is why it needed
`applyNat_forRange_invariant_idx`.  None of the pre-existing uniform loop rules could state it. -/

/-- The outer loop's invariant: correct below `2^(1+t)`, clean above, address intact.

⚠★★★★★ THE CLEAN CLAUSE IS BOUNDED BY `2^k` — the product BLOCK, not the whole tail.  An unbounded
`∀ S, 2^(1+t) ≤ S → h (ppBase + S) = false` would say every wire above `ppBase` is zero, which at
the shipped `gLoop3Step` layout (`Layout.cfg3`: `pp = ⟨47,64,1⟩`, `help = ⟨111,18,1⟩`) swallows the
HELPER register — a register limbs 4/5/6 of the same step gadget write.  The consumer's hypothesis
would then be unsatisfiable anywhere inside the step, while still passing `#verify_clean`.  The
conclusion was always bounded by `2^k`; only the hypothesis was not. -/
def ppInvAt (addr : Nat → Bool) (k ppBase addrBase t : Nat) (h : Nat → Bool) : Prop :=
  (∀ S, S < 2 ^ (1 + t) → h (ppBase + S) = ppSpec k addr S)
    ∧ (∀ S, 2 ^ (1 + t) ≤ S → S < 2 ^ k → h (ppBase + S) = false)
    ∧ (∀ j, j < k → h (addrBase + j) = addr j)

/-- **★★★★★ ONE OUTER ITERATION DOUBLES THE CORRECT PREFIX.** -/
theorem ppOuter_step (env0 : VarEnv) (k t addrBase ppBase : Nat)
    (htk : 1 + t < k) (hdisj : addrBase + k ≤ ppBase)
    (addr : Nat → Bool) (h : Nat → Bool)
    (hinv : ppInvAt addr k ppBase addrBase t h) :
    ppInvAt addr k ppBase addrBase (t + 1)
      (Circ.applyNat (("i", 1 + t) :: env0) (ppOuterBody (.lit addrBase) (.lit ppBase)) h) := by
  obtain ⟨hlow, hhigh, hadr⟩ := hinv
  have hpow : (0 : Nat) < 2 ^ (1 + t) := pow_pos (by omega) _
  -- the block bound, available because the outer index has not yet reached the top
  have hpk : 2 ^ (1 + t) < 2 ^ k := Nat.pow_lt_pow_right (by omega) htk
  have hpk1 : 2 ^ (1 + (t + 1)) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hdbl : 2 ^ (1 + (t + 1)) = 2 ^ (1 + t) + 2 ^ (1 + t) := by
    have : 1 + (t + 1) = (1 + t) + 1 := by omega
    rw [this, pow_succ]; omega
  -- the free CX: entry `2^i` becomes `addr i`
  set h' := setBit h (ppBase + 2 ^ (1 + t))
      (xor (h (ppBase + 2 ^ (1 + t))) (h (addrBase + (1 + t)))) with hh'
  have hcx : Circ.applyNat (("i", 1 + t) :: env0)
      (Circ.CX (.add (.lit addrBase) (.var "i")) (.add (.lit ppBase) (.pow (.lit 2) (.var "i")))) h
      = h' := rfl
  have hh'_at : h' (ppBase + 2 ^ (1 + t)) = addr (1 + t) := by
    rw [hh']
    show (if ppBase + 2 ^ (1 + t) = ppBase + 2 ^ (1 + t) then _ else _) = _
    rw [if_pos rfl, hhigh _ (Nat.le_refl _) hpk, hadr _ htk]
    simp
  have hh'_off : ∀ p, p ≠ ppBase + 2 ^ (1 + t) → h' p = h p := by
    intro p hp; rw [hh']; show (if p = ppBase + 2 ^ (1 + t) then _ else h p) = _; rw [if_neg hp]
  -- the inner cascade, at this outer index
  have hinner := ppInner_effect (("i", 1 + t) :: env0) (1 + t) addrBase ppBase rfl
    (by omega) h'
  show ppInvAt addr k ppBase addrBase (t + 1)
    (Circ.applyNat (("i", 1 + t) :: env0) (ppInner (.lit addrBase) (.lit ppBase))
      (Circ.applyNat (("i", 1 + t) :: env0)
        (Circ.CX (.add (.lit addrBase) (.var "i")) (.add (.lit ppBase) (.pow (.lit 2) (.var "i")))) h))
  rw [hcx]
  obtain ⟨hA, hB⟩ := hinner
  refine ⟨fun S hS => ?_, fun S hS hSk => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_trichotomy S (2 ^ (1 + t)) with hlt | heq | hgt
    · rw [hB _ (fun S' h1 h2 => by omega), hh'_off _ (by omega)]
      exact hlow S hlt
    · subst heq
      rw [hB _ (fun S' h1 h2 => by omega), hh'_at]
      exact (ppSpec_pow k (1 + t) htk addr).symm
    · have hS0lt : S - 2 ^ (1 + t) < 2 ^ (1 + t) := by omega
      have hS0ge : 1 ≤ S - 2 ^ (1 + t) := by omega
      have hidx : ppBase + S = ppBase + (S - 2 ^ (1 + t)) + 2 ^ (1 + t) := by omega
      rw [hidx, hA (S - 2 ^ (1 + t)) hS0ge hS0lt]
      have e1 : h' (ppBase + (S - 2 ^ (1 + t)) + 2 ^ (1 + t)) = false := by
        rw [hh'_off _ (by omega),
          show ppBase + (S - 2 ^ (1 + t)) + 2 ^ (1 + t)
            = ppBase + (S - 2 ^ (1 + t) + 2 ^ (1 + t)) by omega]
        exact hhigh _ (by omega) (by omega)
      have e2 : h' (ppBase + (S - 2 ^ (1 + t))) = ppSpec k addr (S - 2 ^ (1 + t)) := by
        rw [hh'_off _ (by omega)]; exact hlow _ hS0lt
      have e3 : h' (addrBase + (1 + t)) = addr (1 + t) := by
        rw [hh'_off _ (by omega)]; exact hadr _ htk
      rw [e1, e2, e3,
        show S = (S - 2 ^ (1 + t)) + 2 ^ (1 + t) by omega,
        ppSpec_add_two_pow k (1 + t) (S - 2 ^ (1 + t)) htk hS0lt addr]
      simp
  · rw [hB _ (fun S' h1 h2 => by omega), hh'_off _ (by omega)]
    exact hhigh S (by omega) hSk
  · rw [hB _ (fun S' h1 h2 => by omega), hh'_off _ (by omega)]
    exact hadr j hj

/-! ## §8. ★★★★★ `powerProduct` COMPUTES THE POWER PRODUCTS — the theorem

The two leading gates establish the invariant at `t = 0`: `X ppBase` writes the empty product
`pp[0] = 1`, and `CX addrBase (ppBase+1)` writes `pp[1] = addr[0]`.  §7 then doubles the correct
prefix `k-1` times, reaching `2^k`. -/

/-- **★★★★★ THE VALUE THEOREM.**  Run the frozen `powerProduct` on a clean power-product register
with the address register below it; every entry `S < 2^k` ends holding the conjunction of the
address bits `S` selects.

★ At ∀ `k`, ∀ layout, ∀ input — and on the SHIPPED body, which `ppBody_is_library`
(`Unlookup/Bodies.lean:87`) anchors to `gidneyGadgets.find "powerProduct"` by `rfl`.

⇒ This is the statement every measured-release coherence theorem was waiting on: instantiated at
`S := S' + 2^i` it is exactly `measBitUncompute_perfect`'s `hbit`, `measANDUncompute_perfect`'s
`hAND` and `measWordUncompute_perfect`'s `hword`. -/
theorem ppBody_value (env : VarEnv) (k addrBase ppBase : Nat)
    (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase)
    (f : Nat → Bool) (hclean : ∀ S, S < 2 ^ k → f (ppBase + S) = false) :
    ∀ S, S < 2 ^ k →
      Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) f (ppBase + S)
        = ppSpec k (fun j => f (addrBase + j)) S := by
  intro S hS
  set addr : Nat → Bool := fun j => f (addrBase + j) with haddr
  have h2k : 2 ≤ 2 ^ k := by
    calc (2 : Nat) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hbase0 : f ppBase = false := hclean 0 (by omega)
  set f1 : Nat → Bool := setBit f ppBase (!(f ppBase)) with hf1
  set f2 : Nat → Bool := setBit f1 (ppBase + 1) (xor (f1 (ppBase + 1)) (f1 addrBase)) with hf2
  have hf1_off : ∀ p, p ≠ ppBase → f1 p = f p := by
    intro p hp; rw [hf1]; show (if p = ppBase then _ else f p) = _; rw [if_neg hp]
  have hf1_at : f1 ppBase = true := by
    rw [hf1]; show (if ppBase = ppBase then _ else _) = _; rw [if_pos rfl, hbase0]; rfl
  have hf2_off : ∀ p, p ≠ ppBase + 1 → f2 p = f1 p := by
    intro p hp; rw [hf2]; show (if p = ppBase + 1 then _ else f1 p) = _; rw [if_neg hp]
  have hf2_at : f2 (ppBase + 1) = addr 0 := by
    rw [hf2]
    show (if ppBase + 1 = ppBase + 1 then _ else _) = _
    rw [if_pos rfl, hf1_off _ (by omega), hf1_off _ (by omega)]
    have : f (ppBase + 1) = false := hclean 1 (by omega)
    rw [this, haddr]
    show xor false (f addrBase) = f (addrBase + 0)
    simp
  -- the invariant holds at t = 0, after the two leading gates
  have hinv0 : ppInvAt addr k ppBase addrBase 0 f2 := by
    refine ⟨fun T hT => ?_, fun T hT hTk => ?_, fun j hj => ?_⟩
    · have h2 : (2 : Nat) ^ (1 + 0) = 2 := by norm_num
      rw [h2] at hT
      interval_cases T
      · rw [show ppBase + 0 = ppBase by omega, hf2_off _ (by omega), hf1_at]
        exact (ppSpec_zero k addr).symm
      · rw [hf2_at]
        have := ppSpec_pow k 0 hk addr
        rw [pow_zero] at this
        exact this.symm
    · have h2 : (2 : Nat) ^ (1 + 0) = 2 := by norm_num
      rw [h2] at hT
      rw [hf2_off _ (by omega), hf1_off _ (by omega)]
      exact hclean T hTk
    · rw [hf2_off _ (by omega), hf1_off _ (by omega)]
  -- the loop doubles it k-1 times
  have hloop := FormalRV.Contract.CircIR.applyNat_forRange_invariant_idx env "i" (.lit 1) (.lit k)
    (ppOuterBody (.lit addrBase) (.lit ppBase))
    (fun t h => ppInvAt addr k ppBase addrBase t h)
    (fun h t ht hh => ppOuter_step env k t addrBase ppBase (by
      have e1 : (GExpr.lit k).eval env = k := rfl
      have e2 : (GExpr.lit 1).eval env = 1 := rfl
      omega) hdisj addr h hh)
    f2 hinv0
  have hidx : (GExpr.lit k).eval env - (GExpr.lit 1).eval env = k - 1 := rfl
  rw [hidx] at hloop
  have hkk : 1 + (k - 1) = k := by omega
  show Circ.applyNat env (Circ.forRange "i" (.lit 1) (.lit k)
      (ppOuterBody (.lit addrBase) (.lit ppBase))) f2 (ppBase + S) = _
  have := hloop.1 S (by rw [hkk]; exact hS)
  exact this

/-- **★★★★★ THE AND STEP ON THE CIRCUIT** — the release column's `hbit`/`hAND`/`hword`, discharged
for the shipped gadget: entry `S + 2^i` holds entry `S` conjoined with address bit `i`. -/
theorem ppBody_and_step (env : VarEnv) (k addrBase ppBase : Nat)
    (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase)
    (f : Nat → Bool) (hclean : ∀ S, S < 2 ^ k → f (ppBase + S) = false)
    (i S : Nat) (hi : i < k) (hSlt : S < 2 ^ i) :
    Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) f (ppBase + (S + 2 ^ i))
      = (Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) f (ppBase + S)
          && f (addrBase + i)) := by
  have hSk : S + 2 ^ i < 2 ^ k := by
    have h1 : S + 2 ^ i < 2 ^ i * 2 := by omega
    have h2 : 2 ^ i * 2 = 2 ^ (i + 1) := by rw [pow_succ]
    have h3 : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [ppBody_value env k addrBase ppBase hk hdisj f hclean (S + 2 ^ i) hSk,
    ppBody_value env k addrBase ppBase hk hdisj f hclean S (by omega),
    ppSpec_add_two_pow k i S hi hSlt (fun j => f (addrBase + j))]

/-! ## §9. ⚠ NOT VACUOUS

`#verify_clean` cannot see vacuity: a theorem whose hypotheses are unsatisfiable passes it exactly
like a real one.  §8's three hypotheses (`1 ≤ k`, `addrBase + k ≤ ppBase`, clean register) are
therefore discharged HERE at a concrete witness, by actually applying the theorem — so the
instantiation is a proof that they are jointly satisfiable, not an assertion. -/

/-- ⚠★★★ THE HYPOTHESES ARE JOINTLY SATISFIABLE — §8 applied at the §2 harness layout. -/
theorem ppBody_value_witness :
    ∀ S, S < 2 ^ 3 → probeOut 3 5 (16 + S) = ppSpec 3 (fun j => probeIn 5 (0 + j)) S :=
  ppBody_value [] 3 0 16 (by omega) (by omega) (probeIn 5) (fun S _ => by simp [probeIn])

-- ⚠★★ …and at that witness the conclusion is a REAL constraint, not `true` everywhere: entry 3 is
-- `addr₀ ∧ addr₁`, which differs between two addresses.
#guard probeOut 3 5 (16 + 3) == false
#guard probeOut 3 3 (16 + 3) == true

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppSpec_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppSpec_pow
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.testBit_add_two_pow_of_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppSpec_add_two_pow
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppSpec_add_two_pow_needs_bound
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppBody_classicalFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppBody_frame_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppBody_preserves_address
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppInner_effect
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppOuter_step
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppBody_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppBody_and_step
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppBody_value_witness
