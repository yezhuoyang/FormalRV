/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle
  ══════════════════════════════════════════════════════════════════════════════
  **TASK B — the `mulAccConst` layout bundle, RE-DERIVED AT THE SHIPPED LAYOUT.**

  ## The defect this module repairs

  `ArithSemanticDischarge.mulAccConst_instantiate_multiplies` — the flagship semantic discharge of
  the coset-prep arithmetic — carries three layout hypotheses

      hv : a + n ≤ d      hgap : a + n ≤ s      hsrc : s + n ≤ d

  which pin the three blocks into the order `accumulator | source | addend`.  **The shipped program
  ships the opposite order**, `source | accumulator | addend`, so `hgap` is FALSE at every one of
  its call sites and the discharge has no instance on the frozen object.

  §1 below CHECKS that claim rather than asserting it.  `shipped_prep_inlines_to_mulAccConst`
  runs the actual compiler (`Circ.instantiate` at the program's own gadget environment `idealEnv`,
  array environment `arrs` and variable environment `idealEnvG`) on the program's own stage-(1)
  call and reads the arguments off the result:

  | shipped call | n | c | s (`srcBase`) | a (`accBase`) | d (`addBase`) |
  |---|---|---|---|---|---|
  | prep on `pBase`, multiply   | 6 | 15 | **0**  | 320 | 340 |
  | prep on `pBase`, uncompute  | 6 | 17 | **0**  | 320 | 340 |
  | prep on `wBase`, multiply   | 6 | 15 | **20** | 320 | 340 |
  | prep on `wBase`, uncompute  | 6 | 17 | **20** | 320 | 340 |

      hv   = 320 + 6 ≤ 340  ✓        hsrc = 0 + 6 ≤ 340  ✓ /  20 + 6 ≤ 340  ✓
      hgap = 320 + 6 ≤ 0    ✗        hgap = 320 + 6 ≤ 20 ✗

  (`shipped_layout_refutes_the_pinned_bundle`.)  The uncompute constant `17` is
  `(2^6 − Ninv) mod 2^6 = (64 − 47) mod 64`, so the second column is the frozen library's own
  uncompute leg, not a variant.

  ## WHY `hgap` was there — and what it is actually doing

  `CertInstances.lean:5419-5422` states it honestly: the hypotheses "pin three blocks into a FIXED
  ORDER".  Tracing `mulAccCellX_step` (`CertInstances.lean:5230-5313`), `hgap` is used **exactly
  once**, at `hsrc2`:

      relocX_gapFrame n a d g₁ (s + j) hv (accBase + n ≤ s + j) (s + j < addBase)

  i.e. only to know that the relocated Cuccaro adder does not disturb the SOURCE register.  It is
  **not** used by the arithmetic: the value clause goes through `ctrlAddConst_adds_conditionally`,
  whose only side condition is `cPrepMasked`'s own `∀ i, ctrlIdx ≠ addBase + i` — and that one
  follows from `hsrc` alone.  Every `prepMasked_frames`/`prepMasked_value` invocation in the cell
  needs only `hv`/`hsrc` too.

  ⇒ `hgap` is a FRAME hypothesis wearing an ordering's clothes.  §2 replaces it by the frame fact
  itself, `SrcFramedByAdder`, and §3–§4 re-run the cell step and the fold against that.  Two
  independent layouts then discharge it, from two frame theorems the repo **already had**:

  * `CertInstances.relocX_gapFrame` — source in the gap `[a+n, d)`: the ORIGINAL bundle;
  * `CertInstances.relocX_frameBelow` — source strictly below the accumulator: **the SHIPPED one**.

  `relocX_frameBelow` already existed (`CertInstances.lean:5726`, written for §54's
  `addConstIntoX_step`); nothing about the adder is re-proved here.

  ## What is delivered

  | § | theorem | |
  |---|---|---|
  | 1 | `shipped_prep_inlines_to_mulAccConst` | the compiler's own answer: `s = 0`/`20`, `a = 320` |
  | 1 | `shipped_layout_refutes_the_pinned_bundle` | `hgap` is FALSE at both prep calls |
  | 2 | `srcFramed_of_gap` / `srcFramed_of_below` | the two orderings, one frame fact |
  | 3–4 | `mulAccCellX_step_framed`, `mulAccX_partial_framed` | the bundle, re-derived |
  | 5 | `mulAccX_multiplies_framed` | strictly generalises `CertInstances.mulAccX_multiplies` |
  | 6 | ★ `mulAccConst_instantiate_multiplies_at_shipped_layout` | the discharge under `s + n ≤ a` |
  | 6 | `mulAccConst_instantiate_workspaceRestored_at_shipped_layout` | …and it composes |
  | 7 | ★ `mulAccConst_multiplies_at_the_shipped_prep_p` / `_w` | AT `n=6, a=320, s=0` / `s=20`, `d=340` |
  | 8 | `mulInPlaceX_multiplies_in_place_at_shipped_layout` | rung 4, same repair |
  | 8 | ★ `cosetPrep_prepares_the_coset_point_at_shipped_layout` | §54's capstone, same repair |
  | 8 | `cosetPrep_at_the_shipped_constants` (+`_moves_the_register`) | AT `bits=6, reg=0`/`20`, `acc=320`, `add=340`, `N=15`, `Ninv=47` |
  | 9 | `srcFramed_fails_on_overlap` | the frame fact is not free — an OVERLAP refutes it |

  ⇒ **`hgap` is NOT load-bearing for the arithmetic.**  The shipped program's coset prep DOES meet
  the gadget's LAYOUT contract; what failed was the contract's spelling, not the circuit.  No
  counterexample is exhibited because none exists at the shipped layout — see §9 for the exact, and
  much narrower, statement that survives about which orderings are excluded.

  ⚠ "Layout contract" is the precise scope.  The workspace-cleanliness hypotheses
  (`hclean`/`hcarry`/`hacc0`) and `mulInPlaceConst`'s inverse precondition are UNCHANGED and
  UNDISCHARGED here; §7 and §8 instantiate the layout constants, not the input state.

  ## ⚠ RESIDUE — stated, not hidden

  1. **The gadget environment.**  §6 is stated at `gidneyGadgets`, matching the rung it transports
     (`ArithSemanticDischarge.mulAccConst_inst_is_the_cell_fold`); the program instantiates at
     `idealEnv = ge2021IdealQFTGadgets ++ ge2021Gadgets ++ gidneyGadgets`.  `envs_agree_on_the_prep_chain`
     checks by `rfl` that the two environments resolve every gadget in the coset-prep chain to the
     SAME definition, so the gap is pure plumbing — but a general `instantiate`-is-`genv`-congruent
     lemma does not exist in this repo and is NOT proved here.
  2. **The rail.**  This is `Circ.applyNat`: the basis-state rail.  `Circ.applyNat` sends `.H` to
     the identity, so §8's capstone is the action on BRANCH `j`, exactly as
     `CertInstances.cosetPrep_prepares_the_coset_point` already records.  Nothing here says
     anything about the superposition the Hadamard layer creates.
  3. **`hclean`/`hcarry`** are the workspace-starts-clean hypotheses, unchanged.  §7 does not
     discharge them from the program — it instantiates the layout constants, not the input state.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets arrs)
open FormalRV.Shor.Program.GE2021IdealQFT (idealEnv idealEnvG ge2021IdealQFTFullShor)
open FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor (rEnv relocX foldl_congr_mem)
open FormalRV.Shor.ProgramAdapters.GE2021CosetBodies (prepMaskedBody prepConstBody hadamardsBody)
open FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional (prepMasked_value prepMasked_frames
  prepConst_value prepConst_frames)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances (mulAccCellX mulAccX
  relocX_addendRestored relocX_ancRestored relocX_gapFrame relocX_frameBelow
  ctrlAddConst_adds_conditionally applyNat_foldl_seq addConstIntoX addConstInto_adds_the_constant
  swapX mulInPlaceX swapX_decode swapX_frame inverse_cancels hadamardsBody_applyNat_id
  cosetPrepRun)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs (CosetPrepPreparesCosetPoint)
open FormalRV.BQAlgo (decodeReg decodeReg_ext decodeReg_congr)

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE SHIPPED TRACE — read off the COMPILER, not off the prose

Nothing in this section is asserted.  `mulAccArgVals` collects the argument lists of every
`mulAccConst` call in a circuit and evaluates them; `Circ.instantiate` at the program's own
`idealEnv`/`arrs`/`idealEnvG` supplies the circuit. -/

/-- The evaluated argument lists of every `mulAccConst` call in a circuit.  Same recursion shape as
`GadgetLedger.callsOf`, which is the repo's existing shallow call collector. -/
def mulAccArgVals (env : VarEnv) : Circ → List (List Nat)
  | .call n args _ => if n = "mulAccConst" then [args.map (fun e => e.eval env [])] else []
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => mulAccArgVals env b
  | .ite _ a b | .seq a b => mulAccArgVals env a ++ mulAccArgVals env b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => mulAccArgVals env b
  | .forRangeDown _ _ b => mulAccArgVals env b
  | _ => []

/-- The left spine of `⨾` (which is `infixr:25`, so the program is right-nested). -/
def spine : Circ → List Circ
  | .seq a b => a :: spine b
  | c => [c]

/-- ★★★★ **THE PROGRAM'S FIRST TWO STAGES ARE THE TWO COSET PREPS**, verbatim
(`GE2021IdealQFT.lean:212-216`).  Quoted as a theorem so §1's trace is about the shipped object and
not about a call this module typed out. -/
theorem shipped_stages_one_and_two :
    (spine ge2021IdealQFTFullShor).take 2
      = [ Circ.call "cosetPrepFromZero"
            [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1, .var "pBase",
             .var "accBase", .var "addBase"] MapExpr.idM
        , Circ.call "cosetPrepFromZero"
            [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0, .var "wBase",
             .var "accBase", .var "addBase"] MapExpr.idM ] := rfl

/-- ★★★★★★ **THE COMPILER'S OWN ANSWER.**  Inlining stage (1) three levels
(`cosetPrepFromZero → mulInPlaceConst → mulAccConst`) produces two `mulAccConst` calls, and their
arguments are `[bits, c, srcBase, accBase, addBase]` =

    [6, 15, 0, 320, 340]   and   [6, 17, 0, 320, 340]

⇒ `srcBase = 0` sits BELOW `accBase = 320`.  `17 = (2^6 − 47) mod 2^6` is the frozen uncompute
constant, so both legs of `mulInPlaceConst` are covered. -/
theorem shipped_prep_inlines_to_mulAccConst :
    mulAccArgVals idealEnvG
        (Circ.instantiate idealEnv arrs 4 idealEnvG
          (.call "cosetPrepFromZero"
            [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1, .var "pBase",
             .var "accBase", .var "addBase"] MapExpr.idM))
      = [[6, 15, 0, 320, 340], [6, 17, 0, 320, 340]]
    ∧ mulAccArgVals idealEnvG
        (Circ.instantiate idealEnv arrs 4 idealEnvG
          (.call "cosetPrepFromZero"
            [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0, .var "wBase",
             .var "accBase", .var "addBase"] MapExpr.idM))
      = [[6, 15, 20, 320, 340], [6, 17, 20, 320, 340]] := ⟨rfl, rfl⟩

/-- ⚠★★★★★★ **`hgap` IS FALSE AT BOTH SHIPPED PREP CALLS** — and the other two hypotheses hold.

This is the whole defect, as one decidable statement.  `hbelow` (the shipped ordering, source
strictly below the accumulator) holds at both, which is what §6 will use. -/
theorem shipped_layout_refutes_the_pinned_bundle :
    -- prep on `pBase`: n = 6, a = 320, s = 0, d = 340
    (320 + 6 ≤ 340) ∧ (0 + 6 ≤ 340) ∧ ¬ (320 + 6 ≤ 0) ∧ (0 + 6 ≤ 320)
    -- prep on `wBase`: n = 6, a = 320, s = 20, d = 340
    ∧ (320 + 6 ≤ 340) ∧ (20 + 6 ≤ 340) ∧ ¬ (320 + 6 ≤ 20) ∧ (20 + 6 ≤ 320) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- ⚠★ **RESIDUE 1, CHECKED.**  The program instantiates at `idealEnv`, the discharge is stated at
`gidneyGadgets`; the two resolve every gadget of the coset-prep chain to the SAME definition.

The fifteen names below are the transitive call closure of `cosetPrepFromZero` inside
`gidneyGadgets`, computed with `GadgetLedger.callsOf`.  ⚠ THAT COMPUTATION IS NOT A THEOREM HERE —
the theorem is the fifteen equalities.  And even together they do NOT prove `Circ.instantiate`
agrees at the two environments: no `instantiate`-is-`genv`-congruent lemma exists in this repo, and
none is proved here.  This bounds the residue to that one plumbing step. -/
theorem envs_agree_on_the_prep_chain :
    idealEnv.find "cosetPrepFromZero" = gidneyGadgets.find "cosetPrepFromZero"
  ∧ idealEnv.find "hadamards" = gidneyGadgets.find "hadamards"
  ∧ idealEnv.find "mulInPlaceConst" = gidneyGadgets.find "mulInPlaceConst"
  ∧ idealEnv.find "mulAccConst" = gidneyGadgets.find "mulAccConst"
  ∧ idealEnv.find "ctrlAddConst" = gidneyGadgets.find "ctrlAddConst"
  ∧ idealEnv.find "addConstInto" = gidneyGadgets.find "addConstInto"
  ∧ idealEnv.find "cPrepMasked" = gidneyGadgets.find "cPrepMasked"
  ∧ idealEnv.find "cPrepConst" = gidneyGadgets.find "cPrepConst"
  ∧ idealEnv.find "relocAdder" = gidneyGadgets.find "relocAdder"
  ∧ idealEnv.find "relocMajChain" = gidneyGadgets.find "relocMajChain"
  ∧ idealEnv.find "relocUmaChainRev" = gidneyGadgets.find "relocUmaChainRev"
  ∧ idealEnv.find "cuccaroMAJ" = gidneyGadgets.find "cuccaroMAJ"
  ∧ idealEnv.find "cuccaroUMA" = gidneyGadgets.find "cuccaroUMA"
  ∧ idealEnv.find "accYSwapG" = gidneyGadgets.find "accYSwapG"
  ∧ idealEnv.find "cxCascade" = gidneyGadgets.find "cxCascade" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §2. ★★★★★ WHAT `hgap` WAS BUYING — the frame fact, named

`hgap` enters `CertInstances.mulAccCellX_step` at exactly one place: to invoke `relocX_gapFrame` on
the SOURCE register.  Name that consequence, and the ordering disappears from the statement. -/

/-- **The relocated adder does not disturb the source register.**  This is the whole content of
`hgap` inside the cell step. -/
def SrcFramedByAdder (n a d s : Nat) : Prop :=
  ∀ (g : Nat → Bool) (j : Nat), j < n → Circ.applyNat (rEnv n a d) relocX g (s + j) = g (s + j)

/-- ★ **The ORIGINAL ordering discharges it** — source in the gap `[a+n, d)`. -/
theorem srcFramed_of_gap (n a d s : Nat) (hv : a + n ≤ d) (hgap : a + n ≤ s) (hsrc : s + n ≤ d) :
    SrcFramedByAdder n a d s :=
  fun g j hj => relocX_gapFrame n a d g (s + j) hv (by omega) (by omega)

/-- ★★★★★ **THE SHIPPED ORDERING DISCHARGES IT TOO** — source strictly BELOW the accumulator.

`relocX_frameBelow` is `CertInstances.lean:5726`, already in the repo (it was written for §54's
`addConstIntoX_step`).  Nothing about the adder is re-proved. -/
theorem srcFramed_of_below (n a d s : Nat) (hv : a + n ≤ d) (hbelow : s + n ≤ a) :
    SrcFramedByAdder n a d s :=
  fun g j hj => relocX_frameBelow n a d g (s + j) hv (by omega)

/-! ## §3. ★★★★★ THE CELL STEP, RE-DERIVED AGAINST THE FRAME FACT

Line for line `CertInstances.mulAccCellX_step`, with `hgap` deleted and its one use replaced by
`hfr`.  Every other step is unchanged — which is the evidence that `hgap` was never doing
arithmetic work. -/

/-- ★★★★★ **ONE SHIFT-AND-ADD CELL, AT ANY LAYOUT THAT FRAMES ITS SOURCE.**

Four conclusions, as in `CertInstances`: the accumulator's new value, the addend block clean again,
the carry clean again, the source register untouched. -/
theorem mulAccCellX_step_framed (n a d s c i : Nat) (g : Nat → Bool)
    (hv : a + n ≤ d) (hsrc : s + n ≤ d) (hi : i < n)
    (hfr : SrcFramedByAdder n a d s)
    (hclean : ∀ j, j < n → g (d + j) = false)
    (hcarry : g (d + n) = false) :
    (decodeReg (fun j => a + j) n (Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g)
      = (decodeReg (fun j => a + j) n g + (if g (s + i) then (c * 2 ^ i) % 2 ^ n else 0)) % 2 ^ n)
    ∧ (∀ j, j < n →
        Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g (d + j) = false)
    ∧ (Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g (d + n) = false)
    ∧ (∀ j, j < n →
        Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g (s + j) = g (s + j)) := by
  have hdisj : ∀ m, s + i ≠ d + m := by intro m; omega
  set ci := (c * 2 ^ i) % 2 ^ n with hci
  set P := prepMaskedBody (.lit (s + i)) (.var "addBase") (.lit ci) (.var "n") with hP
  set E := rEnv n a d with hE
  set g1 := Circ.applyNat E P g with hg1
  set g2 := Circ.applyNat E relocX g1 with hg2
  have hcell : Circ.applyNat E (mulAccCellX n a d s c i) g = Circ.applyNat E P g2 := rfl
  -- (i) the load leaves the source register alone, so the control value survives to the unload
  have hs1 : ∀ j, j < n → g1 (s + j) = g (s + j) := by
    intro j hj
    exact prepMasked_frames E (.lit (s + i)) (.var "addBase") (.lit ci) (.var "n")
      (s + i) d ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g (s + j)
      (by intro m hm; have : m < n := hm; omega)
  -- ★ THE ONE PLACE `hgap` WAS USED
  have hs2 : ∀ j, j < n → g2 (s + j) = g1 (s + j) := fun j hj => hfr g1 j hj
  have hctrl2 : g2 (s + i) = g (s + i) := by rw [hs2 i hi, hs1 i hi]
  -- (ii) the carry is clean before the add, and clean after it
  have hcar1 : g1 (d + n) = false := by
    rw [hg1, prepMasked_frames E (.lit (s + i)) (.var "addBase") (.lit ci) (.var "n")
      (s + i) d ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g (d + n)
      (by intro m hm; have : m < n := hm; omega)]
    exact hcarry
  have hcar2 : g2 (d + n) = false := relocX_ancRestored n a d g1 hv hcar1
  -- (iii) the addend block: load writes, adder gives back, unload cancels
  have hadd1 : ∀ j, j < n → g1 (d + j) = (Nat.testBit ci j && g (s + i)) := by
    intro j hj
    rw [hg1, prepMasked_value E (.lit (s + i)) (.var "addBase") (.lit ci) (.var "n")
      (s + i) d ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdisj g j hj, hclean j hj]
    simp
  have hadd2 : ∀ j, j < n → g2 (d + j) = (Nat.testBit ci j && g (s + i)) := by
    intro j hj
    rw [hg2, relocX_addendRestored n a d g1 hv j hj, hadd1 j hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcell]
    have hkeep : decodeReg (fun j => a + j) n (Circ.applyNat E P g2)
        = decodeReg (fun j => a + j) n g2 := by
      refine decodeReg_ext _ n _ _ (fun j hj => ?_)
      exact prepMasked_frames E (.lit (s + i)) (.var "addBase") (.lit ci) (.var "n")
        (s + i) d ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g2 (a + j)
        (by intro m hm; have : m < n := hm; omega)
    rw [hkeep, hg2, hg1]
    rw [ctrlAddConst_adds_conditionally n a d ci (s + i) g hv hdisj hclean hcarry]
    have hmm : ci % 2 ^ n = ci := by rw [hci]; exact Nat.mod_mod_of_dvd _ dvd_rfl
    rw [hmm]
  · intro j hj
    rw [hcell, prepMasked_value E (.lit (s + i)) (.var "addBase") (.lit ci) (.var "n")
      (s + i) d ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdisj g2 j hj,
      hadd2 j hj, hctrl2]
    exact Bool.xor_self _
  · rw [hcell, prepMasked_frames E (.lit (s + i)) (.var "addBase") (.lit ci) (.var "n")
      (s + i) d ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g2 (d + n)
      (by intro m hm; have : m < n := hm; omega)]
    exact hcar2
  · intro j hj
    rw [hcell, prepMasked_frames E (.lit (s + i)) (.var "addBase") (.lit ci) (.var "n")
      (s + i) d ci (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g2 (s + j)
      (by intro m hm; have : m < n := hm; omega), hs2 j hj, hs1 j hj]

/-! ## §4. ★★★★★ THE FOLD INVARIANT, RE-DERIVED

Line for line `CertInstances.mulAccX_partial`, over the generalised cell step. -/

/-- ★★★★★ The shift-and-add fold, at every prefix `k ≤ n` of the source bits. -/
theorem mulAccX_partial_framed (n a d s c : Nat)
    (hv : a + n ≤ d) (hsrc : s + n ≤ d) (hfr : SrcFramedByAdder n a d s)
    (f : Nat → Bool)
    (hclean : ∀ j, j < n → f (d + j) = false) (hcarry : f (d + n) = false) :
    ∀ k, k ≤ n →
      (decodeReg (fun j => a + j) n
          ((List.range k).foldl
            (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f)
        = (decodeReg (fun j => a + j) n f + c * decodeReg (fun j => s + j) k f) % 2 ^ n)
      ∧ (∀ j, j < n → ((List.range k).foldl
            (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f)
              (d + j) = false)
      ∧ (((List.range k).foldl
            (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f)
              (d + n) = false)
      ∧ (∀ j, j < n → ((List.range k).foldl
            (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f)
              (s + j) = f (s + j)) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨?_, fun j hj => hclean j hj, hcarry, fun j _ => rfl⟩
      simp only [List.range_zero, List.foldl_nil, decodeReg]
      rw [Nat.mul_zero, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (FormalRV.BQAlgo.BabbushQROM.decodeReg_lt_two_pow _ n f)).symm
  | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      obtain ⟨hvalm, hcleanm, hcarm, hsrcm⟩ := ih (by omega)
      have hstep := mulAccCellX_step_framed n a d s c m
        ((List.range m).foldl
          (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f)
        hv hsrc hmn hfr hcleanm hcarm
      have hfold : (List.range (m + 1)).foldl
            (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f
          = Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c m)
              ((List.range m).foldl
                (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f) := by
        rw [List.range_succ, List.foldl_append]
        rfl
      rw [hfold]
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hstep
      refine ⟨?_, hs2, hs3, fun j hj => by rw [hs4 j hj, hsrcm j hj]⟩
      rw [hs1, hvalm, hsrcm m hmn,
        FormalRV.BQAlgo.BabbushQROM.decodeReg_succ_eq (fun j => s + j) m f]
      cases hb : f (s + m)
      · simp
      · rw [if_pos rfl, if_pos rfl, Nat.mod_add_mod, Nat.add_mod_mod]
        congr 1
        ring

/-! ## §5. ★★★★★ THE HAND-BUILT LOOP MULTIPLIES, AT EITHER ORDERING

`mulAccX_multiplies_framed` strictly generalises `CertInstances.mulAccX_multiplies`:
`generalises_the_original_bundle` derives the original from it in one line. -/

/-- ★★★★★★ **`mulAccX` MULTIPLIES**, with `hgap` replaced by the frame fact. -/
theorem mulAccX_multiplies_framed (n a d s c : Nat)
    (hv : a + n ≤ d) (hsrc : s + n ≤ d) (hfr : SrcFramedByAdder n a d s)
    (f : Nat → Bool)
    (hclean : ∀ j, j < n → f (d + j) = false) (hcarry : f (d + n) = false) :
    decodeReg (fun j => a + j) n (Circ.applyNat (rEnv n a d) (mulAccX n a d s c) f)
      = (decodeReg (fun j => a + j) n f + c * decodeReg (fun j => s + j) n f) % 2 ^ n := by
  have hrun : Circ.applyNat (rEnv n a d) (mulAccX n a d s c) f
      = (List.range n).foldl
          (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f :=
    applyNat_foldl_seq (rEnv n a d) (mulAccCellX n a d s c) (List.range n) Circ.skip f
  rw [hrun]
  exact (mulAccX_partial_framed n a d s c hv hsrc hfr f hclean hcarry n (le_refl n)).1

/-- ★★★★★ …and the workspace comes back, so two of these compose. -/
theorem mulAccX_workspaceRestored_framed (n a d s c : Nat)
    (hv : a + n ≤ d) (hsrc : s + n ≤ d) (hfr : SrcFramedByAdder n a d s)
    (f : Nat → Bool)
    (hclean : ∀ j, j < n → f (d + j) = false) (hcarry : f (d + n) = false) :
    (∀ j, j < n → Circ.applyNat (rEnv n a d) (mulAccX n a d s c) f (d + j) = false)
    ∧ (Circ.applyNat (rEnv n a d) (mulAccX n a d s c) f (d + n) = false)
    ∧ (∀ j, j < n → Circ.applyNat (rEnv n a d) (mulAccX n a d s c) f (s + j) = f (s + j)) := by
  have hrun : Circ.applyNat (rEnv n a d) (mulAccX n a d s c) f
      = (List.range n).foldl
          (fun g i => Circ.applyNat (rEnv n a d) (mulAccCellX n a d s c i) g) f :=
    applyNat_foldl_seq (rEnv n a d) (mulAccCellX n a d s c) (List.range n) Circ.skip f
  obtain ⟨_, h2, h3, h4⟩ :=
    mulAccX_partial_framed n a d s c hv hsrc hfr f hclean hcarry n (le_refl n)
  exact ⟨fun j hj => by rw [hrun]; exact h2 j hj, by rw [hrun]; exact h3,
    fun j hj => by rw [hrun]; exact h4 j hj⟩

/-- ⚠★★★★ **NOTHING WAS LOST: the ORIGINAL bundle is a special case.**

If the repair had quietly weakened the conclusion, this would not typecheck. -/
theorem generalises_the_original_bundle (n a d s c : Nat)
    (hv : a + n ≤ d) (hgap : a + n ≤ s) (hsrc : s + n ≤ d) (f : Nat → Bool)
    (hclean : ∀ j, j < n → f (d + j) = false) (hcarry : f (d + n) = false) :
    decodeReg (fun j => a + j) n (Circ.applyNat (rEnv n a d) (mulAccX n a d s c) f)
      = (decodeReg (fun j => a + j) n f + c * decodeReg (fun j => s + j) n f) % 2 ^ n :=
  mulAccX_multiplies_framed n a d s c hv hsrc (srcFramed_of_gap n a d s hv hgap hsrc) f
    hclean hcarry

/-! ## §6. ★★★★★★ THE DISCHARGE, ON THE COMPILED FROZEN GADGET, AT THE SHIPPED ORDERING

`ArithSemanticDischarge.mulAccConst_inst_is_the_cell_fold` is the compiler transport — the shipped
`mulAccConst`, inlined by `Circ.instantiate` from `gidneyGadgets`, IS the `List.range n` fold of
`mulAccCellX`.  It carries **no layout hypotheses at all**, so it is reused verbatim; only the
arithmetic side changes. -/

/-- ★★★★★★ **`mulAccConst` MULTIPLIES AT THE SHIPPED LAYOUT** — `source | accumulator | addend`.

    decodeReg a n (applyNat E (instantiate gidneyGadgets aenv (fuel+14) env
                                (.call "mulAccConst" [n, c, s, a, d])) f)
      = (decodeReg a n f + c · decodeReg s n f) % 2^n

with `hbelow : s + n ≤ a` in place of `ArithSemanticDischarge`'s `hgap : a + n ≤ s`.  The two
theorems are incomparable as bundles and identical as conclusions.

⚠ **FUEL IS PART OF THE STATEMENT**, exactly as in the theorem this replaces: at `fuel = 0` a
`.call` survives and `Circ.applyNat` is the identity on it
(`ArithSemanticDischarge.mulAccConst_at_low_fuel_is_the_identity`). -/
theorem mulAccConst_instantiate_multiplies_at_shipped_layout
    (aenv : ArrEnv) (n a d s c fuel : Nat) (env E : VarEnv) (f : Nat → Bool)
    (hv : a + n ≤ d) (hbelow : s + n ≤ a)
    (hclean : ∀ j, j < n → f (d + j) = false) (hcarry : f (d + n) = false) :
    decodeReg (fun j => a + j) n
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
          (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f)
      = (decodeReg (fun j => a + j) n f + c * decodeReg (fun j => s + j) n f) % 2 ^ n := by
  rw [ArithSemanticDischarge.mulAccConst_inst_is_the_cell_fold]
  exact (mulAccX_partial_framed n a d s c hv (by omega)
    (srcFramed_of_below n a d s hv hbelow) f hclean hcarry n (le_refl n)).1

/-- ★★★★★ …**AND IT RESTORES ITS WORKSPACE AT THE SHIPPED LAYOUT**, so the two legs of
`mulInPlaceConst` compose. -/
theorem mulAccConst_instantiate_workspaceRestored_at_shipped_layout
    (aenv : ArrEnv) (n a d s c fuel : Nat) (env E : VarEnv) (f : Nat → Bool)
    (hv : a + n ≤ d) (hbelow : s + n ≤ a)
    (hclean : ∀ j, j < n → f (d + j) = false) (hcarry : f (d + n) = false) :
    (∀ j, j < n → Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
        (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f (d + j) = false)
    ∧ (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
        (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f (d + n) = false)
    ∧ (∀ j, j < n → Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
        (.call "mulAccConst" [.lit n, .lit c, .lit s, .lit a, .lit d] MapExpr.idM)) f (s + j) = f (s + j)) := by
  obtain ⟨_, h2, h3, h4⟩ := mulAccX_partial_framed n a d s c hv (by omega)
    (srcFramed_of_below n a d s hv hbelow) f hclean hcarry n (le_refl n)
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [ArithSemanticDischarge.mulAccConst_inst_is_the_cell_fold]; exact h2 j hj
  · rw [ArithSemanticDischarge.mulAccConst_inst_is_the_cell_fold]; exact h3
  · rw [ArithSemanticDischarge.mulAccConst_inst_is_the_cell_fold]; exact h4 j hj

/-- ★★★★★★ **THE DISCHARGE AT AN ARBITRARY CALL SITE, SHIPPED ORDERING** — the form a consumer
inside the program meets, where the five arguments are `GExpr`s rather than literals.  One `rfl`
away, because `Circ.instantiate`'s `.call` arm literalises its arguments before substituting. -/
theorem mulAccConst_instantiate_multiplies_at_shipped_layout_at_any_arguments
    (aenv : ArrEnv) (fuel : Nat) (bE cE sE aE dE : GExpr) (env E : VarEnv) (f : Nat → Bool)
    (hv : aE.eval env aenv + bE.eval env aenv ≤ dE.eval env aenv)
    (hbelow : sE.eval env aenv + bE.eval env aenv ≤ aE.eval env aenv)
    (hclean : ∀ j, j < bE.eval env aenv → f (dE.eval env aenv + j) = false)
    (hcarry : f (dE.eval env aenv + bE.eval env aenv) = false) :
    decodeReg (fun j => aE.eval env aenv + j) (bE.eval env aenv)
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
          (.call "mulAccConst" [bE, cE, sE, aE, dE] MapExpr.idM)) f)
      = (decodeReg (fun j => aE.eval env aenv + j) (bE.eval env aenv) f
          + cE.eval env aenv
            * decodeReg (fun j => sE.eval env aenv + j) (bE.eval env aenv) f)
          % 2 ^ bE.eval env aenv := by
  rw [ArithSemanticDischarge.mulAccConst_call_is_its_literalisation aenv (fuel + 13) env
    bE cE sE aE dE]
  exact mulAccConst_instantiate_multiplies_at_shipped_layout aenv (bE.eval env aenv)
    (aE.eval env aenv) (dE.eval env aenv) (sE.eval env aenv) (cE.eval env aenv) fuel env E f
    hv hbelow hclean hcarry

/-! ## §7. ★★★★★★ AT THE SHIPPED CONSTANTS — anti-vacuity

`n = 6`, `a = 320`, `d = 340`, and `s = 0` (`pBase`) / `s = 20` (`wBase`): the numbers §1 read off
the compiler.  Every layout hypothesis is discharged by `omega`, so these carry NO layout side
condition at all — only `hclean`/`hcarry`, which say the addend workspace starts clean. -/

/-- ★★★★★★ **THE MULTIPLY LEG OF THE `pBase` COSET PREP, DISCHARGED.**  `c = 15 = N`. -/
theorem mulAccConst_multiplies_at_the_shipped_prep_p
    (aenv : ArrEnv) (fuel : Nat) (env E : VarEnv) (f : Nat → Bool)
    (hclean : ∀ j, j < 6 → f (340 + j) = false) (hcarry : f (340 + 6) = false) :
    decodeReg (fun j => 320 + j) 6
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
          (.call "mulAccConst" [.lit 6, .lit 15, .lit 0, .lit 320, .lit 340] MapExpr.idM)) f)
      = (decodeReg (fun j => 320 + j) 6 f + 15 * decodeReg (fun j => 0 + j) 6 f) % 2 ^ 6 :=
  mulAccConst_instantiate_multiplies_at_shipped_layout aenv 6 320 340 0 15 fuel env E f
    (by omega) (by omega) hclean hcarry

/-- ★★★★★★ **THE UNCOMPUTE LEG OF THE `pBase` COSET PREP, DISCHARGED.**
`c = 17 = (2^6 − Ninv) mod 2^6`, the frozen library's own constant. -/
theorem mulAccConst_uncomputes_at_the_shipped_prep_p
    (aenv : ArrEnv) (fuel : Nat) (env E : VarEnv) (f : Nat → Bool)
    (hclean : ∀ j, j < 6 → f (340 + j) = false) (hcarry : f (340 + 6) = false) :
    decodeReg (fun j => 320 + j) 6
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
          (.call "mulAccConst" [.lit 6, .lit 17, .lit 0, .lit 320, .lit 340] MapExpr.idM)) f)
      = (decodeReg (fun j => 320 + j) 6 f + 17 * decodeReg (fun j => 0 + j) 6 f) % 2 ^ 6 :=
  mulAccConst_instantiate_multiplies_at_shipped_layout aenv 6 320 340 0 17 fuel env E f
    (by omega) (by omega) hclean hcarry

/-- ★★★★★★ **THE `wBase` COSET PREP, BOTH LEGS, DISCHARGED** — `s = 20`. -/
theorem mulAccConst_multiplies_at_the_shipped_prep_w
    (aenv : ArrEnv) (fuel : Nat) (env E : VarEnv) (f : Nat → Bool)
    (hclean : ∀ j, j < 6 → f (340 + j) = false) (hcarry : f (340 + 6) = false) :
    decodeReg (fun j => 320 + j) 6
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
          (.call "mulAccConst" [.lit 6, .lit 15, .lit 20, .lit 320, .lit 340] MapExpr.idM)) f)
      = (decodeReg (fun j => 320 + j) 6 f + 15 * decodeReg (fun j => 20 + j) 6 f) % 2 ^ 6
    ∧ decodeReg (fun j => 320 + j) 6
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
          (.call "mulAccConst" [.lit 6, .lit 17, .lit 20, .lit 320, .lit 340] MapExpr.idM)) f)
      = (decodeReg (fun j => 320 + j) 6 f + 17 * decodeReg (fun j => 20 + j) 6 f) % 2 ^ 6 :=
  ⟨mulAccConst_instantiate_multiplies_at_shipped_layout aenv 6 320 340 20 15 fuel env E f
      (by omega) (by omega) hclean hcarry,
   mulAccConst_instantiate_multiplies_at_shipped_layout aenv 6 320 340 20 17 fuel env E f
      (by omega) (by omega) hclean hcarry⟩

/-- ⚠★★★★★ **THE SHIPPED-CONSTANT DISCHARGE IS NOT AN IDENTITY.**

Feed the `pBase` prep a basis state whose source register (`0…5`) holds `3` and whose accumulator
(`320…325`) and workspace are clean.  The accumulator ends at `(0 + 15·3) mod 64 = 45 ≠ 0`.

⇒ the statement above is incompatible with a gadget that does nothing — which
`ArithSemanticDischarge.mulAccConst_at_low_fuel_is_the_identity` shows is a REACHABLE reading of a
careless one. -/
theorem shipped_discharge_is_not_an_identity (aenv : ArrEnv) (fuel : Nat) (env E : VarEnv) :
    decodeReg (fun j => 320 + j) 6
        (Circ.applyNat E (Circ.instantiate gidneyGadgets aenv (fuel + 14) env
          (.call "mulAccConst" [.lit 6, .lit 15, .lit 0, .lit 320, .lit 340] MapExpr.idM))
          (fun p => decide (p = 0 ∨ p = 1)))
      = 45
    ∧ decodeReg (fun j => 320 + j) 6 (fun p => decide (p = 0 ∨ p = 1)) = 0 := by
  constructor
  · rw [mulAccConst_multiplies_at_the_shipped_prep_p aenv fuel env E _
      (fun j hj => by simp only [decide_eq_false_iff_not]; omega)
      (by simp only [decide_eq_false_iff_not]; omega)]
    rfl
  · rfl

/-! ## §8. ★★★★★★ THE SAME REPAIR CARRIES RUNGS 4 AND 5 — `mulInPlaceConst` AND THE CAPSTONE

⚠ `hgap` does not stop at `mulAccConst`.  `CertInstances.mulInPlaceX_multiplies_in_place` (§53) and
`CertInstances.cosetPrep_prepares_the_coset_point` (§54, the arithmetic tier's capstone) both carry
`hgap : accBase + bits ≤ regBase`, so BOTH are equally without an instance at the shipped program.
Both re-derive here, and neither needs new arithmetic:

* the swap already had no ordering hypothesis — `CertInstances.swapX_regs`'s own docstring says "no
  ordering between them, which matters because `mulInPlaceConst` swaps a register that sits ABOVE
  the accumulator";
* the ONE genuinely new lemma is `addConstIntoX_step_gapFrame`: §54 needed the trailing
  `addConstInto` not to disturb the accumulator block, and got it from `relocX_frameBelow` because
  the accumulator sat below.  At the shipped layout the accumulator sits in the adder's GAP
  `[regBase+bits, addBase)`, so the same clause comes from `relocX_gapFrame` instead.  The two
  frame theorems trade places — which is the cleanest possible evidence that this is a frame
  question and not an arithmetic one. -/

/-- ★★★★★ **`addConstInto` DOES NOT REACH INTO THE ADDER'S GAP.**

`CertInstances.addConstIntoX_step`'s fourth clause, mirrored: instead of "everything below the
accumulator is untouched", "everything in `[b+n, d)` is untouched".  Clauses 1–3 are quoted from
the existing theorem, not reproved. -/
theorem addConstIntoX_step_gapFrame (n b d c : Nat) (g : Nat → Bool)
    (hv : b + n ≤ d)
    (hclean : ∀ j, j < n → g (d + j) = false) (hcarry : g (d + n) = false) :
    (decodeReg (fun j => b + j) n (Circ.applyNat (rEnv n b d) (addConstIntoX n c) g)
      = (decodeReg (fun j => b + j) n g + c % 2 ^ n) % 2 ^ n)
    ∧ (∀ j, j < n → Circ.applyNat (rEnv n b d) (addConstIntoX n c) g (d + j) = false)
    ∧ (Circ.applyNat (rEnv n b d) (addConstIntoX n c) g (d + n) = false)
    ∧ (∀ p, b + n ≤ p → p < d → Circ.applyNat (rEnv n b d) (addConstIntoX n c) g p = g p) := by
  obtain ⟨h1, h2, h3, _⟩ :=
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances.addConstIntoX_step n b d c g
      hv hclean hcarry
  refine ⟨h1, h2, h3, ?_⟩
  intro p hp1 hp2
  set E := rEnv n b d with hE
  set P := prepConstBody (.var "addBase") (.lit c) (.var "n") with hP
  set g1 := Circ.applyNat E P g with hg1
  set g2 := Circ.applyNat E relocX g1 with hg2
  have hcell : Circ.applyNat E (addConstIntoX n c) g = Circ.applyNat E P g2 := rfl
  rw [hcell, prepConst_frames E (.var "addBase") (.lit c) (.var "n") d c
    (fun _ => rfl) (fun _ => rfl) g2 p (fun m hm => by have : m < n := hm; omega), hg2,
    relocX_gapFrame n b d g1 p hv hp1 hp2, hg1,
    prepConst_frames E (.var "addBase") (.lit c) (.var "n") d c
      (fun _ => rfl) (fun _ => rfl) g p (fun m hm => by have : m < n := hm; omega)]

/-- ★★★★★★ **RUNG 4 AT THE SHIPPED LAYOUT** — `mulInPlaceConst` multiplies the register in place,
with `hbelow : regBase + n ≤ accBase` in place of `hgap : accBase + n ≤ regBase`.

Same four conclusions as `CertInstances.mulInPlaceX_multiplies_in_place`; the proof is that theorem's
with the two `mulAccX` calls routed through §5's framed versions. -/
theorem mulInPlaceX_multiplies_in_place_at_shipped_layout
    (n accBase regBase addBase c cinv : Nat)
    (hn : 0 < n) (hbelow : regBase + n ≤ accBase) (hv : accBase + n ≤ addBase)
    (hcinv : cinv < 2 ^ n) (hinv : (c * cinv) % 2 ^ n = 1)
    (f : Nat → Bool)
    (hacc0 : ∀ j, j < n → f (accBase + j) = false)
    (hclean : ∀ j, j < n → f (addBase + j) = false)
    (hcarry : f (addBase + n) = false) :
    (decodeReg (fun j => regBase + j) n
        (Circ.applyNat (rEnv n accBase addBase) (mulInPlaceX n accBase regBase addBase c cinv) f)
      = (c * decodeReg (fun j => regBase + j) n f) % 2 ^ n)
    ∧ (decodeReg (fun j => accBase + j) n
        (Circ.applyNat (rEnv n accBase addBase) (mulInPlaceX n accBase regBase addBase c cinv) f)
      = 0)
    ∧ (∀ j, j < n → Circ.applyNat (rEnv n accBase addBase)
        (mulInPlaceX n accBase regBase addBase c cinv) f (addBase + j) = false)
    ∧ (Circ.applyNat (rEnv n accBase addBase)
        (mulInPlaceX n accBase regBase addBase c cinv) f (addBase + n) = false) := by
  have hsrc : regBase + n ≤ addBase := by omega
  have hfr : SrcFramedByAdder n accBase addBase regBase :=
    srcFramed_of_below n accBase addBase regBase hv hbelow
  have hM : 1 < 2 ^ n := by
    calc (1 : Nat) = 2 ^ 0 := rfl
      _ < 2 ^ n := Nat.pow_lt_pow_right (by omega) hn
  have hdis : ∀ i j, i < n → j < n → regBase + i ≠ accBase + j := by intro i j hi hj; omega
  set E := rEnv n accBase addBase with hE
  set c' := (2 ^ n - cinv) % 2 ^ n with hc'
  set X := decodeReg (fun j => regBase + j) n f with hX
  -- stage 1: acc ← c·X
  set h1 := Circ.applyNat E (mulAccX n accBase addBase regBase c) f with hh1
  obtain ⟨h1clean, h1carry, h1reg⟩ :=
    mulAccX_workspaceRestored_framed n accBase addBase regBase c hv hsrc hfr f hclean hcarry
  have h1acc : decodeReg (fun j => accBase + j) n h1 = (c * X) % 2 ^ n := by
    rw [hh1, mulAccX_multiplies_framed n accBase addBase regBase c hv hsrc hfr f hclean hcarry,
      FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_zero _ n f hacc0, Nat.zero_add]
  have h1regv : decodeReg (fun j => regBase + j) n h1 = X :=
    decodeReg_ext _ n _ _ (fun j hj => h1reg j hj)
  -- stage 2: swap (no ordering hypothesis)
  set h2 := Circ.applyNat E (swapX n regBase accBase) h1 with hh2
  obtain ⟨h2regv, h2accv⟩ := swapX_decode E n regBase accBase h1 hdis
  have h2clean : ∀ j, j < n → h2 (addBase + j) = false := by
    intro j hj
    rw [hh2, swapX_frame E n regBase accBase h1 (addBase + j)
      (fun i hi => by omega) (fun i hi => by omega)]
    exact h1clean j hj
  have h2carry : h2 (addBase + n) = false := by
    rw [hh2, swapX_frame E n regBase accBase h1 (addBase + n)
      (fun i hi => by omega) (fun i hi => by omega)]
    exact h1carry
  -- stage 3: uncompute
  have hcell : Circ.applyNat E (mulInPlaceX n accBase regBase addBase c cinv) f
      = Circ.applyNat E (mulAccX n accBase addBase regBase c') h2 := rfl
  obtain ⟨h3clean, h3carry, h3reg⟩ :=
    mulAccX_workspaceRestored_framed n accBase addBase regBase c' hv hsrc hfr h2 h2clean h2carry
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcell, decodeReg_ext _ n _ h2 (fun j hj => h3reg j hj), h2regv, h1acc]
  · rw [hcell, mulAccX_multiplies_framed n accBase addBase regBase c' hv hsrc hfr h2
      h2clean h2carry, h2accv, h1regv, h2regv, h1acc, hc']
    exact inverse_cancels n c cinv X hM hcinv hinv
  · intro j hj; rw [hcell]; exact h3clean j hj
  · rw [hcell]; exact h3carry

/-- ★★★★★★ **THE CAPSTONE AT THE SHIPPED LAYOUT** — `cosetPrepFromZero` prepares the coset point
when the register sits BELOW the accumulator, which is how the program ships it.

Branch `j` of the prep leaves the register holding `k + j·N mod 2^bits` and the scratch clean —
`CosetPrepPreparesCosetPoint`, the spec fixed in `GadgetSpecs` §16, both clauses.

⚠ **RAIL.**  `Circ.applyNat` sends `.H` to the identity, so this is the action on branch `j`, not a
statement about the superposition the Hadamard layer creates.  Identical caveat to
`CertInstances.cosetPrep_prepares_the_coset_point`; the H layer is CARRIED in `cosetPrepRun` rather
than dropped, so the blindness stays visible in the object. -/
theorem cosetPrep_prepares_the_coset_point_at_shipped_layout
    (bits cm N Ninv k regBase accBase addBase j : Nat)
    (hbits : 0 < bits)
    (hbelow : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hNinv : Ninv < 2 ^ bits) (hinv : (N * Ninv) % 2 ^ bits = 1)
    (f : Nat → Bool)
    (hacc0 : ∀ i, i < bits → f (accBase + i) = false)
    (hclean : ∀ i, i < bits → f (addBase + i) = false)
    (hcarry : f (addBase + bits) = false)
    (hj : decodeReg (fun i => regBase + i) bits f = j) :
    CosetPrepPreparesCosetPoint bits N k regBase accBase j
      (cosetPrepRun bits cm N Ninv k regBase accBase addBase f) := by
  have hsrc : regBase + bits ≤ addBase := by omega
  set g1 := Circ.applyNat (rEnv bits accBase addBase)
    (mulInPlaceX bits accBase regBase addBase N Ninv) f with hg1
  have hrun : cosetPrepRun bits cm N Ninv k regBase accBase addBase f
      = Circ.applyNat (rEnv bits regBase addBase) (addConstIntoX bits k) g1 := by
    rw [hg1]
    show Circ.applyNat (rEnv bits regBase addBase) (addConstIntoX bits k)
        (Circ.applyNat (rEnv bits accBase addBase)
          (mulInPlaceX bits accBase regBase addBase N Ninv)
          (Circ.applyNat (rEnv bits regBase addBase)
            (hadamardsBody (.lit regBase) (.lit cm)) f)) = _
    rw [hadamardsBody_applyNat_id]
  obtain ⟨h1reg, h1acc, h1clean, h1carry⟩ :=
    mulInPlaceX_multiplies_in_place_at_shipped_layout bits accBase regBase addBase N Ninv hbits
      hbelow hv hNinv hinv f hacc0 hclean hcarry
  rw [← hg1] at h1reg h1acc h1clean h1carry
  have h1accBit : ∀ i, i < bits → g1 (accBase + i) = false := by
    intro i hi
    have hb := FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit (fun m => accBase + m) bits g1 i hi
    rw [h1acc] at hb
    simpa using hb.symm
  -- ★ the trailing `addConstInto` adds `k` into the REGISTER, and the accumulator now sits in its GAP
  obtain ⟨h2reg, _, _, h2gap⟩ :=
    addConstIntoX_step_gapFrame bits regBase addBase k g1 hsrc h1clean h1carry
  have hval : decodeReg (fun i => regBase + i) bits
      (cosetPrepRun bits cm N Ninv k regBase accBase addBase f) = (k + j * N) % 2 ^ bits := by
    rw [hrun, h2reg, h1reg, hj, ← Nat.add_mod]
    congr 1
    ring
  constructor
  · intro i hi
    have hb := FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit (fun m => regBase + m) bits
      (cosetPrepRun bits cm N Ninv k regBase accBase addBase f) i hi
    rw [hval] at hb
    exact hb.symm
  · intro i hi
    rw [hrun, h2gap _ (by omega) (by omega)]
    exact h1accBit i hi

/-- ★★★★★★ **THE CAPSTONE, AT THE SHIPPED CONSTANTS.**  `bits = 6`, `regBase = 0` (`pBase`),
`accBase = 320`, `addBase = 340`, `N = 15`, `Ninv = 47`, `k = 1` — every number read off `fullEnvG`
by §1 — and the `wBase` prep at `regBase = 20`, `k = 0`.

The two layout hypotheses are discharged by `omega`; `15 * 47 % 64 = 1` by `norm_num`.  What
remains hypothetical is only the input state (`hacc0`/`hclean`/`hcarry`, the workspace starts
clean) and the branch value `j` — which is what "prepares from zero" means. -/
theorem cosetPrep_at_the_shipped_constants (j : Nat) (f : Nat → Bool)
    (hacc0 : ∀ i, i < 6 → f (320 + i) = false)
    (hclean : ∀ i, i < 6 → f (340 + i) = false)
    (hcarry : f (340 + 6) = false) :
    (decodeReg (fun i => 0 + i) 6 f = j →
      CosetPrepPreparesCosetPoint 6 15 1 0 320 j (cosetPrepRun 6 2 15 47 1 0 320 340 f))
    ∧ (decodeReg (fun i => 20 + i) 6 f = j →
      CosetPrepPreparesCosetPoint 6 15 0 20 320 j (cosetPrepRun 6 2 15 47 0 20 320 340 f)) :=
  ⟨fun hj => cosetPrep_prepares_the_coset_point_at_shipped_layout 6 2 15 47 1 0 320 340 j
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num) f hacc0 hclean hcarry hj,
   fun hj => cosetPrep_prepares_the_coset_point_at_shipped_layout 6 2 15 47 0 20 320 340 j
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num) f hacc0 hclean hcarry hj⟩

/-- ⚠★★★★★ **THE SHIPPED CAPSTONE'S HYPOTHESES ARE SATISFIABLE, AND THE GADGET MOVES THE
REGISTER.**

Feed the `pBase` prep the all-zero state: `hacc0`/`hclean`/`hcarry` hold, the branch is `j = 0`, and
the register comes out holding `(1 + 0·15) mod 64 = 1` while the accumulator stays clean.  Wire
`pBase + 0` therefore ends `true` where it started `false`.

⇒ the §8 capstone is not compatible with a gadget that returns its input, and its premise bundle is
not empty.  (`15 · 47 mod 64 = 1` — `fullEnvG`'s `Ninv` really is the inverse at `bits = 6`, which
is the repair recorded at `GE2021Paper.lean:1240-1247`.) -/
theorem cosetPrep_at_the_shipped_constants_moves_the_register :
    (15 * 47) % 2 ^ 6 = 1
    ∧ CosetPrepPreparesCosetPoint 6 15 1 0 320 0
        (cosetPrepRun 6 2 15 47 1 0 320 340 (fun _ => false))
    ∧ cosetPrepRun 6 2 15 47 1 0 320 340 (fun _ => false) (0 + 0) = true := by
  have hcap := (cosetPrep_at_the_shipped_constants 0 (fun _ => false)
      (fun i _ => rfl) (fun i _ => rfl) rfl).1 rfl
  refine ⟨by norm_num, hcap, ?_⟩
  rw [hcap.1 0 (by omega)]
  rfl

/-! ## §9. ⚠ WHAT IS **NOT** CLAIMED — the narrow statement that survives about ordering

`hgap` is refuted as a NECESSARY condition, not as a sufficient one.  What the frame fact still
demands is that the source register be disjoint from the accumulator block AND from the addend
block, and that it not sit inside the adder's own support.  Two orderings meet that: source in the
gap `[a+n, d)` (the original bundle) and source strictly below `a` (the shipped one).  An OVERLAP
is still fatal, and that is a real exclusion, not a formality — the theorem below exhibits it.

⇒ so the honest form of the `CertInstances.lean:5419-5422` docstring is: the hypotheses pin the
blocks into a fixed order, and a DIFFERENT fixed order — the shipped one — works equally well; what
is genuinely forced is DISJOINTNESS. -/

/-- ⚠★★★★ **THE FRAME FACT IS NOT VACUOUS: an OVERLAPPING layout refutes it.**

At `n = 2`, `a = 0`, `d = 4`, `s = 0` the "source" IS the accumulator, and the relocated adder
changes it: fed the state with `a`-bit 0 and the addend block holding `1`, wire `0` flips.  So
`SrcFramedByAdder` genuinely constrains the layout — it is not a hypothesis every triple satisfies,
and the two discharges in §2 are doing work.

⇒ this is also the exact shape of the counterexample a load-bearing `hgap` would have needed, and
it does NOT fire at `s + n ≤ a`: it needs the blocks to MEET. -/
theorem srcFramed_fails_on_overlap : ¬ SrcFramedByAdder 2 0 4 0 := by
  intro h
  have h0 := h (fun p => decide (p = 4)) 0 (by omega)
  exact Bool.noConfusion h0

/-- ⚠★★★★★ **AND THE TWO SHIPPED TRIPLES DO SATISFY IT** — `srcFramed_of_below` at the numbers §1
read off the compiler, so §6–§8 are not conditional on anything unproved about the layout. -/
theorem shipped_triples_are_framed :
    SrcFramedByAdder 6 320 340 0 ∧ SrcFramedByAdder 6 320 340 20 :=
  ⟨srcFramed_of_below 6 320 340 0 (by omega) (by omega),
   srcFramed_of_below 6 320 340 20 (by omega) (by omega)⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.shipped_stages_one_and_two
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.shipped_prep_inlines_to_mulAccConst
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.shipped_layout_refutes_the_pinned_bundle
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.envs_agree_on_the_prep_chain
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.srcFramed_of_gap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.srcFramed_of_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccCellX_step_framed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccX_partial_framed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccX_multiplies_framed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccX_workspaceRestored_framed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.generalises_the_original_bundle
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccConst_instantiate_multiplies_at_shipped_layout
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccConst_instantiate_workspaceRestored_at_shipped_layout
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccConst_instantiate_multiplies_at_shipped_layout_at_any_arguments
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccConst_multiplies_at_the_shipped_prep_p
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccConst_uncomputes_at_the_shipped_prep_p
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulAccConst_multiplies_at_the_shipped_prep_w
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.shipped_discharge_is_not_an_identity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.addConstIntoX_step_gapFrame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.mulInPlaceX_multiplies_in_place_at_shipped_layout
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.cosetPrep_prepares_the_coset_point_at_shipped_layout
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.cosetPrep_at_the_shipped_constants
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.cosetPrep_at_the_shipped_constants_moves_the_register
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.srcFramed_fails_on_overlap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle.shipped_triples_are_framed

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ShippedLayoutBundle
