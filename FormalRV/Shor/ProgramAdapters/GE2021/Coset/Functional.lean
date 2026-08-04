/-
  FormalRV.Shor.ProgramAdapters.GE2021.Coset.Functional
  ─────────────────────────────────────────────────────
  CERTIFICATE tier.  THE SEMANTIC COLUMN for the coset-preparation arm's constant-load leaves —
  the **first value theorems about any Arm-B gadget**.

  Before this session that arm's entire evidence was `#guard cmp!` over `partial def flatC`
  (kernel-opaque, creating no declaration).  `Coset/Anchor.lean` then proved the cross-IR half at
  ∀-parameters: the shipped `cPrepConst` / `cPrepMasked` lower to
  `Audit.Gidney2025.RealModexpLoop2Contig.prepConst` / `prepMasked`.  This module spends that,
  transporting the six finished obligation lemmas onto the SHIPPED gadgets.

  Nothing here is re-derived.  Every proof is `rw [prepConstBody_toGate …]` followed by the
  existing theorem — which is the point: the cross-IR theorem is what made an entire finished
  obligation set applicable to a program it was never written about.

  ## What each leaf now has, at ∀ parameters

  | | `cPrepConst` | `cPrepMasked` |
  |---|---|---|
  | what it writes | `prepConst_value` — XORs constant bit `i` into `addBase+i` | `prepMasked_value` — XORs `c.testBit i && ctrl` |
  | frame | `prepConst_frames` | `prepMasked_frames` |
  | uncompute | `prepConst_involutive'` — re-applying clears | `prepMasked_involutive'` |

  Involutivity is the load-bearing one for the arm: `addConstInto` and `ctrlAddConst` are both
  `load ; relocated add ; unload`, and "unload" is literally the same gadget applied twice.

  ## ⚠ The rail, and the hypothesis

  These are `Circ.applyNat` statements — the reversible rail — which is correct here: the constant
  loads are `X` / `CX` sweeps with no measurement, so `classicalFree` holds and `applyNat` is not
  blind to them.  (Contrast Arm A above the adder, where the QROM's `Circ.mz` forces `denote`.)

  The `noVar`-style hypotheses (`the base / constant / control expression does not read the loop
  binder "i"`) come from `Coset/Anchor.lean` and are discharged by `rfl` at the shipped spellings —
  `shipped_prepConst_hyps` there, and §3 here.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Anchor
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Bodies
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
  (prepConst prepMasked prepConst_at_gen prepConst_frame prepConst_involutive
   prepMasked_at_gen prepMasked_frame prepMasked_involutive)
open FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor
open FormalRV.Shor.ProgramAdapters.GE2021CosetBodies
open FormalRV.Shor.ProgramAdapters.CircGateBridge (applyNat_eq_of_toGate_eq)

set_option autoImplicit false

/-! ## §1. The action bridge — from the `toGate` equation to `Circ.applyNat`

`CircGateBridge.applyNat_eq_of_toGate_eq` needs three Bool side conditions, all `rfl` here because
the bodies are `X` / `CX` / `ite` / `forRange` and nothing else. -/

theorem prepConstBody_basisDefined (addBaseE cE nE : GExpr) :
    (prepConstBody addBaseE cE nE).basisDefined = true := rfl

theorem prepConstBody_classicalFree (addBaseE cE nE : GExpr) :
    (prepConstBody addBaseE cE nE).classicalFree = true := rfl

theorem prepConstBody_ctrlFree (addBaseE cE nE : GExpr) :
    (prepConstBody addBaseE cE nE).ctrlFree = true := rfl

theorem prepMaskedBody_basisDefined (ctrlIdxE addBaseE cE nE : GExpr) :
    (prepMaskedBody ctrlIdxE addBaseE cE nE).basisDefined = true := rfl

theorem prepMaskedBody_classicalFree (ctrlIdxE addBaseE cE nE : GExpr) :
    (prepMaskedBody ctrlIdxE addBaseE cE nE).classicalFree = true := rfl

theorem prepMaskedBody_ctrlFree (ctrlIdxE addBaseE cE nE : GExpr) :
    (prepMaskedBody ctrlIdxE addBaseE cE nE).ctrlFree = true := rfl

/-- **★ The shipped `cPrepConst` ACTS as `prepConst`**, on every basis state, at every parameter. -/
theorem prepConstBody_applyNat (env : VarEnv) (addBaseE cE nE : GExpr) (addBase c : Nat)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c) (f : Nat → Bool) :
    Circ.applyNat env (prepConstBody addBaseE cE nE) f
      = Gate.applyNat (prepConst addBase c (nE.eval env [])) f :=
  applyNat_eq_of_toGate_eq (prepConstBody_basisDefined addBaseE cE nE)
    (prepConstBody_classicalFree addBaseE cE nE) (prepConstBody_ctrlFree addBaseE cE nE)
    (prepConstBody_toGate env addBaseE cE nE addBase c haddr hc) f

/-- **★ …and `cPrepMasked` as `prepMasked`.** -/
theorem prepMaskedBody_applyNat (env : VarEnv) (ctrlIdxE addBaseE cE nE : GExpr)
    (ctrlIdx addBase c : Nat)
    (hctrl : ∀ k : Nat, ctrlIdxE.eval (("i", (0 : Nat) + k) :: env) [] = ctrlIdx)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c) (f : Nat → Bool) :
    Circ.applyNat env (prepMaskedBody ctrlIdxE addBaseE cE nE) f
      = Gate.applyNat (prepMasked ctrlIdx addBase c (nE.eval env [])) f :=
  applyNat_eq_of_toGate_eq (prepMaskedBody_basisDefined ctrlIdxE addBaseE cE nE)
    (prepMaskedBody_classicalFree ctrlIdxE addBaseE cE nE)
    (prepMaskedBody_ctrlFree ctrlIdxE addBaseE cE nE)
    (prepMaskedBody_toGate env ctrlIdxE addBaseE cE nE ctrlIdx addBase c hctrl haddr hc) f

/-! ## §2. ★★ THE SEMANTICS, transported onto the shipped gadgets -/

/-- **★★ `cPrepConst` WRITES THE CONSTANT.**  Wire `addBase + i` is XORed with bit `i` of `c`, for
every `i` below the width — so on a clean addend block it loads `c`, and on a loaded one it clears
it.  This is the shipped program, at every parameter. -/
theorem prepConst_value (env : VarEnv) (addBaseE cE nE : GExpr) (addBase c : Nat)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c) (f : Nat → Bool)
    (i : Nat) (hi : i < nE.eval env []) :
    Circ.applyNat env (prepConstBody addBaseE cE nE) f (addBase + i)
      = xor (f (addBase + i)) (c.testBit i) := by
  rw [prepConstBody_applyNat env addBaseE cE nE addBase c haddr hc f]
  exact prepConst_at_gen addBase c f (nE.eval env []) i hi

/-- **★★ `cPrepMasked` writes the constant GATED BY THE CONTROL.** -/
theorem prepMasked_value (env : VarEnv) (ctrlIdxE addBaseE cE nE : GExpr)
    (ctrlIdx addBase c : Nat)
    (hctrl : ∀ k : Nat, ctrlIdxE.eval (("i", (0 : Nat) + k) :: env) [] = ctrlIdx)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c)
    (hdisj : ∀ i, ctrlIdx ≠ addBase + i) (f : Nat → Bool)
    (i : Nat) (hi : i < nE.eval env []) :
    Circ.applyNat env (prepMaskedBody ctrlIdxE addBaseE cE nE) f (addBase + i)
      = xor (f (addBase + i)) (c.testBit i && f ctrlIdx) := by
  rw [prepMaskedBody_applyNat env ctrlIdxE addBaseE cE nE ctrlIdx addBase c hctrl haddr hc f]
  exact prepMasked_at_gen ctrlIdx addBase c f hdisj (nE.eval env []) i hi

/-- **★ `cPrepConst` FRAMES** — it touches nothing outside `[addBase, addBase + n)`. -/
theorem prepConst_frames (env : VarEnv) (addBaseE cE nE : GExpr) (addBase c : Nat)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c) (f : Nat → Bool)
    (p : Nat) (hp : ∀ i, i < nE.eval env [] → p ≠ addBase + i) :
    Circ.applyNat env (prepConstBody addBaseE cE nE) f p = f p := by
  rw [prepConstBody_applyNat env addBaseE cE nE addBase c haddr hc f]
  exact prepConst_frame addBase c f (nE.eval env []) p hp

/-- **★ `cPrepMasked` frames.** -/
theorem prepMasked_frames (env : VarEnv) (ctrlIdxE addBaseE cE nE : GExpr)
    (ctrlIdx addBase c : Nat)
    (hctrl : ∀ k : Nat, ctrlIdxE.eval (("i", (0 : Nat) + k) :: env) [] = ctrlIdx)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c) (f : Nat → Bool)
    (p : Nat) (hp : ∀ i, i < nE.eval env [] → p ≠ addBase + i) :
    Circ.applyNat env (prepMaskedBody ctrlIdxE addBaseE cE nE) f p = f p := by
  rw [prepMaskedBody_applyNat env ctrlIdxE addBaseE cE nE ctrlIdx addBase c hctrl haddr hc f]
  exact prepMasked_frame ctrlIdx addBase c f (nE.eval env []) p hp

/-! ## §3. ★★ INVOLUTIVITY — the arm's load-bearing fact

`addConstInto` and `ctrlAddConst` are both `load ; relocated add ; unload`, where "unload" is the
SAME gadget re-applied.  That the second application undoes the first is what makes the addend
block clean again, and it is what every ancilla certificate above these leaves will need. -/

/-- **★★ Re-applying the shipped `cPrepConst` restores the state exactly.** -/
theorem prepConst_involutive' (env : VarEnv) (addBaseE cE nE : GExpr) (addBase c : Nat)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c) (f : Nat → Bool) (p : Nat) :
    Circ.applyNat env (prepConstBody addBaseE cE nE)
        (Circ.applyNat env (prepConstBody addBaseE cE nE) f) p = f p := by
  rw [prepConstBody_applyNat env addBaseE cE nE addBase c haddr hc f,
      prepConstBody_applyNat env addBaseE cE nE addBase c haddr hc _]
  exact prepConst_involutive addBase c (nE.eval env []) f p

/-- **★★ …and the masked one.** -/
theorem prepMasked_involutive' (env : VarEnv) (ctrlIdxE addBaseE cE nE : GExpr)
    (ctrlIdx addBase c : Nat)
    (hctrl : ∀ k : Nat, ctrlIdxE.eval (("i", (0 : Nat) + k) :: env) [] = ctrlIdx)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c)
    (hdisj : ∀ i, ctrlIdx ≠ addBase + i) (f : Nat → Bool) (p : Nat) :
    Circ.applyNat env (prepMaskedBody ctrlIdxE addBaseE cE nE)
        (Circ.applyNat env (prepMaskedBody ctrlIdxE addBaseE cE nE) f) p = f p := by
  rw [prepMaskedBody_applyNat env ctrlIdxE addBaseE cE nE ctrlIdx addBase c hctrl haddr hc f,
      prepMaskedBody_applyNat env ctrlIdxE addBaseE cE nE ctrlIdx addBase c hctrl haddr hc _]
  exact prepMasked_involutive ctrlIdx addBase c (nE.eval env []) f hdisj p

/-! ## §4. ANTI-VACUITY — the hypotheses are dischargeable and the gadgets ACT -/

/-- The `noVar`-style hypotheses close by `rfl` at the SHIPPED spellings, so §2–§3 are not stated
about parameters nothing supplies. -/
theorem shipped_hyps (env : VarEnv) :
    (∀ k : Nat, (GExpr.var "addBase").eval (("i", (0 : Nat) + k) :: env) []
        = (GExpr.var "addBase").eval env [])
      ∧ (∀ k : Nat, (GExpr.var "c").eval (("i", (0 : Nat) + k) :: env) []
        = (GExpr.var "c").eval env [])
      ∧ (∀ k : Nat, (GExpr.var "ctrlIdx").eval (("i", (0 : Nat) + k) :: env) []
        = (GExpr.var "ctrlIdx").eval env []) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **★ The load really loads.**  At `addBase = 10, c = 5 = 0b101, n = 3` the shipped gadget takes
the clean block to `1, 0, 1` — so `prepConst_value` is about a gadget that writes, not one that
happens to leave everything alone. -/
theorem prepConst_writes :
    Circ.applyNat [("addBase", 10), ("c", 5), ("n", 3)]
        (prepConstBody (.var "addBase") (.var "c") (.var "n")) (fun _ => false) 10 = true
      ∧ Circ.applyNat [("addBase", 10), ("c", 5), ("n", 3)]
        (prepConstBody (.var "addBase") (.var "c") (.var "n")) (fun _ => false) 11 = false
      ∧ Circ.applyNat [("addBase", 10), ("c", 5), ("n", 3)]
        (prepConstBody (.var "addBase") (.var "c") (.var "n")) (fun _ => false) 12 = true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [prepConstBody_applyNat _ _ _ _ 10 5 (fun _ => rfl) (fun _ => rfl)]
      decide

/-- **★ …and the mask really masks**: with the control LOW the same gadget is the identity, so the
`f ctrlIdx` factor in `prepMasked_value` is load-bearing rather than decorative. -/
theorem prepMasked_control_load_bearing :
    Circ.applyNat [("ctrlIdx", 0), ("addBase", 10), ("c", 5), ("n", 3)]
        (prepMaskedBody (.var "ctrlIdx") (.var "addBase") (.var "c") (.var "n"))
        (fun _ => false) 10 = false
      ∧ Circ.applyNat [("ctrlIdx", 0), ("addBase", 10), ("c", 5), ("n", 3)]
        (prepMaskedBody (.var "ctrlIdx") (.var "addBase") (.var "c") (.var "n"))
        (fun p => decide (p = 0)) 10 = true := by
  refine ⟨?_, ?_⟩ <;>
    · rw [prepMaskedBody_applyNat _ _ _ _ _ 0 10 5 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
      decide


/-! ## §5. ⚠ THE H-ERASURE, at the level of the ACTION

`Coset/Bodies.lean` proves `hadamards` is `basisDefined = false` and that `Circ.denote` returns the
state unchanged.  The `Circ.toGate` counterpart cannot live there: it has to be phrased about
`Gate.applyNat`, and R11 forbids a SYNTAX module to import `Arithmetic.Correctness`.  It belongs
here, and it is the reason the coset prep's semantics is NOT in this module. -/

/-- **★ `Circ.toGate` erases the coset prep's superposition step.**  The lowered gate acts as the
identity on every basis state, at every base, width and environment.

⚠ Not a TERM equality — `toGate` of the loop is a chain of `Gate.seq _ Gate.I` and `Gate.seq I I`
is not syntactically `I`.  The action is what matters, and the action is nothing.

Consequence, stated so it is not rediscovered by proving something empty: a `Represents` or
`FunctionalCorrect` for `cosetPrepFromZero` on the `Gate`, `denote` or `EGate` rail is a true
theorem about a circuit with **no Hadamards**.  `Circ.toBaseCom` is the only H-faithful route, and
plan §3 Arm B records that `GateLangLower.lean` has three defs and zero theorems. -/
theorem hadamards_toGate_acts_as_identity (env : VarEnv) (baseE nE : GExpr) (f : Nat → Bool) :
    Gate.applyNat (Circ.toGate env (hadamardsBody baseE nE)) f = f := by
  show Gate.applyNat ((List.range _).foldl _ Gate.I) f = _
  have hgen : ∀ (l : List Nat) (g : Gate),
      Gate.applyNat
        (l.foldl (fun acc k => Gate.seq acc
          (Circ.toGate (("i", (GExpr.lit 0).eval env [] + k) :: env)
            (Circ.H (baseE.add (.var "i"))))) g) f
      = Gate.applyNat g f := by
    intro l
    induction l with
    | nil => intro g; rfl
    | cons k ks ih => intro g; exact ih _
  exact hgen _ Gate.I


/-! ## §6. ★★★ `relocAdder`'s SEMANTICS — the transplant the cross-IR result unlocks

`RelocatedTransport.lean` ships a COMPLETE finished obligation bundle for `relocatedAdderCircuit`.
It was unusable on the shipped program because nothing related the two.  `Coset/Anchor.lean`'s
`relocAdder_represents` is that relation, so this is a one-line transport — which is the whole
point of the cross-IR column. -/

/-- **★★★ THE SHIPPED `relocAdder` ADDS.**  The accumulator `[accBase, accBase+n)` afterwards
decodes to `(augend + addend) mod 2^n`, reading the addend from `[addBase, addBase+n)` — on the
frozen program, at every `n`, `accBase`, `addBase` and every basis state.

Two honest side conditions, both from `relocated_sumCorrect` and neither added here: the blocks must
not overlap (`accBase + n ≤ addBase`) and the carry-in at `addBase + n` must be clean. -/
theorem relocAdder_sumCorrect (n accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + n ≤ addBase) (hclean : f (addBase + n) = false) :
    decodeReg (fun i => accBase + i) n
        (Circ.applyNat (rEnv n accBase addBase) relocX f)
      = (decodeReg (fun i => accBase + i) n f
          + decodeReg (fun i => addBase + i) n f) % 2 ^ n := by
  rw [relocAdder_represents n accBase addBase f]
  exact relocated_sumCorrect n accBase addBase f hv hclean

/-- **★ …and it is WELL-TYPED** at any dimension covering the block — the cheapest obligation,
stated separately because a lowering consumer needs it without needing the value. -/
theorem relocAdder_wellTyped (n accBase addBase dim : Nat) (hv : accBase + n ≤ addBase)
    (hdim : addBase + n + 1 ≤ dim) :
    Gate.WellTyped dim (relocatedAdderCircuit accBase addBase n) :=
  relocated_wellTyped n accBase addBase dim hv hdim

/-- **Anti-vacuity: the shipped adder really adds.**  At `n = 2`, `accBase = 0`, `addBase = 2`,
augend `1` and addend `1`, the accumulator decodes to `2`. -/
theorem relocAdder_sumCorrect_witness :
    decodeReg (fun i => 0 + i) 2
        (Circ.applyNat (rEnv 2 0 2) relocX (fun p => decide (p = 0 ∨ p = 2))) = 2 := by
  rw [relocAdder_represents 2 0 2]
  decide

end FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepConstBody_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepMaskedBody_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepConst_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepMasked_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepConst_frames
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepMasked_frames
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepConst_involutive'
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepMasked_involutive'
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.shipped_hyps
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepConst_writes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.prepMasked_control_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.hadamards_toGate_acts_as_identity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.relocAdder_sumCorrect
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.relocAdder_wellTyped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetFunctional.relocAdder_sumCorrect_witness
