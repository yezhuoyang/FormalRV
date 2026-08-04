import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityFragment
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Spec
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Layout
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★ THE DENSITY COLUMN, ∀ LAYOUT — the parametric route

`DensityStepChannels` discharges `dSafe` by REFLECTION (`dSafeB` + `rfl`) at the shipped witnesses
`Layout.cfg3` / `Layout.cfg4`.  That is a real theorem about the frozen program, and it has one
weakness the repo names explicitly: **`rfl` pins ONE instance, exactly as `decide` would.**

This module removes that weakness for the paper's `mx_rz` release column.  Nothing here evaluates:
every wire condition is derived from SYMBOLIC hypotheses by the `dSafe` introduction calculus
(`CircMzFragment` §7d), so the result holds at every width, every offset and every register
placement satisfying the stated bounds.

## THE OBJECT

`powerProductRelease` (`GidneyPrograms.lean:439-452`) is the paper's measurement-based uncompute of
the power products (2505.15917 main.tex:1502/:1514/:1520).  It is the gadget the whole density
column turned on: `CircEGateBridge.mzPeep?` cannot see its `mx_rz` cell, which is why `lookupPP` —
and therefore `gLoop3Step` — sat outside the fragment until `isMxRz` and `dSem` existed.

★ ANCHORING.  The circuit below is `Circ.expand envD 1 (Circ.call "powerProductRelease" …)` — the
frozen environment, at SYMBOLIC arguments.  `Circ.expand` substitutes textually, so passing the
parameter names back in reproduces the shipped body verbatim; `ppRelease_is_envD` pins that by
`rfl`, so this is the shipped gadget and not a transcription that resembles it.

## THE HYPOTHESES, AND WHY EACH IS FORCED

For address width `K`, address base `A`, product base `P`, offset `off`, device `dim`:

* `hpp   : off + P + 2 ^ K ≤ dim` — the product register must fit.  The highest wire the release
  touches is `P + S + 2^i` with `S < 2^i` and `i < K`, i.e. `< P + 2^K`.
* `haddr : off + A + K ≤ dim` — the address register must fit; the fixups read `A + i`, `i < K`.
* `hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P` — the two bands must not overlap.  ⚠ NOT decoration: it is
  what makes each fixup `CZ (P+S) (A+i)` a genuine two-wire controlled phase.  A layout that
  aliased them would emit `controlled_Rz w w`, which is not a controlled phase at all, and
  `ppRelease_dSafe_needs_disjointness` is the control that fails for exactly that reason.

⚠ `2 ^ K`, not `K`: the product register is EXPONENTIAL in the address width.  Writing `P + K` here
would be the classic off-by-a-register-size vacuity — the bound would hold and the theorem would be
about a circuit that does not fit.
-/

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment (inl)
open FormalRV.Shor.Program.Gidney2025Direct (envD gOnePrime gApproxModexp)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Spec
open FormalRV.Shor.ProgramAdapters.Gidney2025.Layout (cfg3 cfg3_valid cfg4)

set_option autoImplicit false

/-- The frozen `powerProductRelease`, inlined at SYMBOLIC arguments. -/
def ppRelease : Circ :=
  inl "powerProductRelease" [GExpr.var "k", GExpr.var "addrBase", GExpr.var "ppBase"] 1

/-- ★★★ ANCHOR — this IS the shipped body, not a transcription of it.  If the frozen gadget ever
changes shape, this `rfl` fails and every theorem below fails with it. -/
theorem ppRelease_is_envD :
    ppRelease =
      Circ.seq
        (Circ.forRangeDown "i" (GExpr.var "k")
          (Circ.forRange "S" (GExpr.lit 1) (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))
            (mxRzCell
              (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
              (Circ.CZ (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                (GExpr.add (GExpr.var "addrBase") (GExpr.var "i"))))))
        (Circ.seq
          (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "k")
            (Circ.CX (GExpr.add (GExpr.var "addrBase") (GExpr.var "i"))
              (GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))))
          (Circ.X (GExpr.var "ppBase"))) := rfl

/-- The environment the gadget's three parameters live in. -/
def envOf (K A P : Nat) : VarEnv := [("k", K), ("addrBase", A), ("ppBase", P)]

/-! ## §1. ★★★★★ THE PARAMETRIC WIRE CONDITIONS

No `rfl` on a closed term anywhere below: `dim`, `off`, `K`, `A`, `P` and `aenv` are all universally
quantified. -/

theorem ppRelease_dSafe (dim off K A P : Nat) (aenv : ArrEnv)
    (hd : 0 < dim)
    (hpp : off + P + 2 ^ K ≤ dim)
    (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P) :
    dSafe dim off ppRelease (envOf K A P) aenv := by
  rw [ppRelease_is_envD]
  -- every band bound below is `2 ^ i ≤ 2 ^ K` for `i < K`, so name it once
  have hpow : ∀ i, i < K → 2 ^ i * 2 ≤ 2 ^ K := by
    intro i hi
    calc 2 ^ i * 2 = 2 ^ (i + 1) := by rw [pow_succ]
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_)
  · -- the release loop: `forRangeDown i < k` of `forRange S ∈ [1, 2^i)` of the `mx_rz` cell
    refine dSafe_forRangeDown_of hd (fun i hi => ?_)
    have hiK : i < K := hi
    have h2 := hpow i hiK
    refine dSafe_forRange_of hd (fun s hs => ?_)
    -- the loop binds `S ↦ 1 + s` with `s < 2 ^ i - 1`, so `1 + s < 2 ^ i`
    have hs' : 1 + s < 2 ^ i := by
      have : s < 2 ^ i - 1 := hs
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      omega
    refine dSafe_mxRz dim off _ _ _ _ ?_ ?_
    · -- the released wire `P + (1+s) + 2^i` is inside the product band
      show off + (P + (1 + s) + 2 ^ i) < dim
      omega
    · -- the fixup `CZ (P + (1+s)) (A + i)` — two bounds and the DISTINCTNESS the layout supplies
      refine ⟨?_, ?_, ?_⟩
      · show off + (P + (1 + s)) < dim
        omega
      · show off + (A + i) < dim
        omega
      · show P + (1 + s) ≠ A + i
        omega
  · -- the Clifford uncopy of the `k` singletons
    refine dSafe_forRange_of hd (fun i hi => ?_)
    have hiK : i < K := by
      have : i < K - 0 := hi
      omega
    have h2 := hpow i hiK
    have hpos : 0 < 2 ^ (0 + i) := Nat.two_pow_pos (0 + i)
    have h2' : 2 ^ (0 + i) * 2 ≤ 2 ^ K := by
      have : (0 : Nat) + i = i := by omega
      rw [this]; exact h2
    refine ⟨?_, ?_, ?_⟩
    · show off + (A + (0 + i)) < dim
      omega
    · show off + (P + 2 ^ (0 + i)) < dim
      omega
    · show A + (0 + i) ≠ P + 2 ^ (0 + i)
      omega
  · -- the `|1⟩` slot
    have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
    show off + P < dim
    omega

/-! ## §1b. ★★★★★ THE ∀-LAYOUT CHANNEL — the deliverable -/

/-- The syntactic half, at symbolic arguments.  ⚠ Cheap `rfl`: `dFrag` is structural, so it does not
unroll a single loop — unlike `dSafeB`, which is why the reflective route does not scale and this
one does. -/
theorem ppRelease_dFrag : dFrag ppRelease = true := by rfl

/-- ★★★★★ **THE PAPER'S `mx_rz` RELEASE COLUMN, AT EVERY LAYOUT.**

For ANY device width, offset, address width, and address/product register placement satisfying the
three band hypotheses: the frozen `powerProductRelease` lowers, and its density channel on a
computational basis state is exactly its `dSem` semantics.

★ THIS IS THE STATEMENT `rfl` COULD NOT MAKE.  `DensityStepChannels` proves the same shape at ONE
witness; here `dim`, `off`, `K`, `A`, `P` and `aenv` are all universally quantified, so it composes
at RSA scale rather than at a 111-wire probe.

⚠ SCOPE unchanged: `pureOf → pureOf` is the channel's computational-basis DIAGONAL.  It carries no
coherence, and it does not say the release computes any particular value. -/
theorem ppRelease_channel (dim off K A P : Nat) (aenv : ArrEnv)
    (hd : 0 < dim)
    (hpp : off + P + 2 ^ K ≤ dim)
    (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim, ppRelease.toBaseCom aenv dim (envOf K A P) off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim (dSem aenv off ppRelease (envOf K A P) f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim hd ppRelease ppRelease_dFrag aenv (envOf K A P) off
      (ppRelease_dSafe dim off K A P aenv hd hpp haddr hdisj)
  exact ⟨C, hC, hv f⟩


/-! ## §1c. ★★★★★ FROM THE LAYOUT SPEC — `Valid` plus ONE absolute hypothesis

§1b's three band hypotheses are still hand-supplied.  §1c derives them from the layout spec itself,
so the ONLY inputs are `c.Valid` (all relative) and `off + c.footprint ≤ dim` (the one absolute
fact no relative spec can carry).

⚠ THIS IS WHY `footprint` HAD TO BE BUILT.  Before it, `LoopThreeStepCfg` had no aggregate width at
all, so there was no way to state "this layout fits this device" — and every wire bound had to be
asserted by hand at one witness.  `Spec.LoopThreeStepCfg.footprint` / `pp_hi_le` / `addr_hi_le` and
`SReg.hi_flat` are consumed HERE; they are not decoration. -/

/-- ★★★★★ **THE `mx_rz` RELEASE COLUMN FITS ANY VALID LAYOUT THAT FITS THE DEVICE.**

`K = 2 * c.w3` is the address width `lookupPP` passes down; `A`/`P` are the shipped registers.
Every band inequality comes from `Valid`:
* `pp_cap` + `pp_flat` + `hi_flat` ⇒ the product register holds all `2 ^ (2·w3)` rows;
* `addr_width` + `addr_flat` + `hi_flat` ⇒ the address register holds its `2·w3` wires;
* `addr_pp` ⇒ the two bands do not overlap, in whichever order they are placed. -/
theorem ppRelease_dSafe_of_valid (c : LoopThreeStepCfg) (hv : c.Valid) (dim off : Nat)
    (hcap : off + c.footprint ≤ dim) (aenv : ArrEnv) :
    dSafe dim off ppRelease (envOf (2 * c.w3) c.addr.base c.pp.base) aenv := by
  have hppf := LoopThreeStepCfg.pp_flat hv
  have haf := LoopThreeStepCfg.addr_flat hv
  have hppc := LoopThreeStepCfg.pp_cap hv
  have hac := LoopThreeStepCfg.addr_width hv
  have hpphi : c.pp.hi = c.pp.base + c.pp.count := SReg.hi_flat hppf
  have hahi : c.addr.hi = c.addr.base + c.addr.count := SReg.hi_flat haf
  have hpple := LoopThreeStepCfg.pp_hi_le c
  have hale := LoopThreeStepCfg.addr_hi_le c
  have hpos : 0 < 2 ^ (2 * c.w3) := Nat.two_pow_pos _
  refine ppRelease_dSafe dim off (2 * c.w3) c.addr.base c.pp.base aenv (by omega) (by omega)
    (by omega) ?_
  -- disjointness, in whichever order the layout places the two bands
  rcases LoopThreeStepCfg.addr_pp hv with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- ★★★★★ **AND THE CHANNEL, FROM `Valid` ALONE.**  The end state of the parametric route for this
column: no evaluation, no witness, no hand-supplied band — a layout that satisfies the paper's own
validity predicate and fits the device has this density channel. -/
theorem ppRelease_channel_of_valid (c : LoopThreeStepCfg) (hv : c.Valid) (dim off : Nat)
    (hcap : off + c.footprint ≤ dim) (aenv : ArrEnv) (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      ppRelease.toBaseCom aenv dim (envOf (2 * c.w3) c.addr.base c.pp.base) off = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (dSem aenv off ppRelease (envOf (2 * c.w3) c.addr.base c.pp.base) f) := by
  have hpos : 0 < 2 ^ (2 * c.w3) := Nat.two_pow_pos _
  have hppf := LoopThreeStepCfg.pp_flat hv
  have hppc := LoopThreeStepCfg.pp_cap hv
  have hpphi : c.pp.hi = c.pp.base + c.pp.count := SReg.hi_flat hppf
  have hpple := LoopThreeStepCfg.pp_hi_le c
  obtain ⟨C, hC, hv'⟩ :=
    dFrag_channel_dSem dim (by omega) ppRelease ppRelease_dFrag aenv _ off
      (ppRelease_dSafe_of_valid c hv dim off hcap aenv)
  exact ⟨C, hC, hv' f⟩

/-! ### ⚠ THE TWO ROUTES AGREE — the parametric theorem SUBSUMES the reflective witness -/

/-- ★★ `cfg3`'s aggregate footprint is 129.

⚠⚠ CORRECTED: an earlier docstring called this a cross-check between "two computations by
completely different means".  Taken literally that was WRONG — `DensityStepChannels.dim3` is
DEFINED as `cfg3.help.hi`, and `footprint = max (… help.hi)` absorbs to the same field of the same
record, so this equation is `max`-absorption, not agreement between routes.

★ THE REAL CROSS-CHECK IS A DIFFERENT TRIPLE, and it does hold: `DensityStepChannels.g3_dSafe_k0`
(the circuit's wire conditions HOLD at 129) together with `g3_dSafe_refuses_128` (they FAIL at 128)
pins 129 as the MINIMAL width the circuit needs — by kernel evaluation over the gadget — and that
number coincides with the layout's declared footprint below.  It is the refutation at 128 that makes
it a check rather than a restatement. -/
theorem cfg3_footprint_eq : cfg3.footprint = 129 := rfl

/-- ★★ The same cross-check for loop 4: `cfg4`'s aggregate footprint is exactly the width the
reflective route measured for `gLoop4Step` (`DensityStepChannels.dim4 = 45`).

⚠ HONEST NOTE: `LoopFourStepCfg`'s footprint machinery has no OTHER consumer yet — `gLoop4Step`'s
parametric wire-condition discharge is not written.  It is built here because the loop-3 route needs
its twin and because this agreement is worth pinning, not because it is already load-bearing. -/
theorem cfg4_footprint_eq : cfg4.footprint = 45 := rfl

/-- ★★★★★ …so the ∀-layout theorem, instantiated at the SHIPPED layout, reproduces the witness
result with NO evaluation at all.  This is the check that the parametric route is about the same
object the reflective one was. -/
theorem ppRelease_channel_at_cfg3 (aenv : ArrEnv) (f : Nat → Bool) :
    ∃ C : BaseCom 129,
      ppRelease.toBaseCom aenv 129 (envOf (2 * cfg3.w3) cfg3.addr.base cfg3.pp.base) 0 = some C
      ∧ c_eval C (pureOf 129 f)
        = pureOf 129 (dSem aenv 0 ppRelease
            (envOf (2 * cfg3.w3) cfg3.addr.base cfg3.pp.base) f) :=
  ppRelease_channel_of_valid cfg3 cfg3_valid 129 0 (by rw [cfg3_footprint_eq]) aenv f

/-! ## §2. ⚠ CONTROLS — the hypotheses are each load-bearing, and the statement is inhabited -/

/-- ⚠★★★★★ NOT VACUOUS.  The hypotheses are simultaneously satisfiable at a REAL layout — the
shipped `cfg3` address/product registers (`addr = ⟨41,6,1⟩`, `pp = ⟨47,64,1⟩`, `K = 2*w3 = 6`),
inside `cfg3.pp.hi = 111` wires.  Without this the theorem above could be true and empty. -/
theorem ppRelease_hyps_inhabited :
    0 < 111 ∧ 0 + 47 + 2 ^ 6 ≤ 111 ∧ 0 + 41 + 6 ≤ 111 ∧ (47 + 2 ^ 6 ≤ 41 ∨ 41 + 6 ≤ 47) :=
  ⟨by omega, by omega, by omega, Or.inr (by omega)⟩

/-- ★★ …and instantiating at those parameters gives the wire conditions with no evaluation. -/
theorem ppRelease_dSafe_at_cfg3_registers (aenv : ArrEnv) :
    dSafe 111 0 ppRelease (envOf 6 41 47) aenv :=
  ppRelease_dSafe 111 0 6 41 47 aenv (by omega) (by omega) (by omega) (Or.inr (by omega))

/-- ⚠★★★★★ NEGATIVE #1, ATTRIBUTABLE TO `hpp` — the width bound is TIGHT.  One wire fewer and the
product-register hypothesis is unsatisfiable, so the theorem does not apply.  ★ Note what is
refuted: the HYPOTHESIS, at the shipped parameters — which is the honest parametric analogue of
"`dSafeB 110 … = false`". -/
theorem ppRelease_hpp_is_tight : ¬ (0 + 47 + 2 ^ 6 ≤ 110) := by omega

/-- ★★★★★ **THE REAL REFUTATION — about the CIRCUIT, not about a numeral.**  At one wire fewer the
frozen `powerProductRelease`'s wire conditions are FALSE, via `not_dSafe_of_dSafeB`: the kernel
evaluates `dSafeB` on the gadget and the reflection bridge turns the `false` into `¬ dSafe`.

⚠ The arithmetic statement above mentions no `dSafe`, no circuit and no `envD`, so on its own it is
NOT evidence about the gadget — it is only the hypothesis-level shadow of THIS theorem.  The same
caveat applies to `ppRelease_aliased_fixup_violates_dSafe` and `ppBuild_needs_positive_width`. -/
theorem ppRelease_dSafe_refuses_110 : ¬ dSafe 110 0 ppRelease (envOf 6 41 47) [] :=
  not_dSafe_of_dSafeB (by rfl)

/-- ⚠★★★★★ NEGATIVE #2, ATTRIBUTABLE TO `hdisj` — and the sharpest control here.  If the address
and product bands OVERLAP, the disjointness hypothesis is false; and it is not a formality, because
the proof consumes it exactly where the fixup `CZ (P+S) (A+i)` needs its two wires to DIFFER.  A
layout that aliased them would emit `controlled_Rz w w`, which is not a controlled phase.

Here `A = 47 = P`: the address is placed on top of the product register. -/
theorem ppRelease_dSafe_needs_disjointness :
    ¬ (47 + 2 ^ 6 ≤ 47 ∨ 47 + 6 ≤ 47) := by
  rintro (h | h) <;> omega

/-- ⚠★★★ …and the aliasing it would cause is REAL, not hypothetical: at `P = A` the fixup's control
and target coincide at `S = i`, so `dSafe`'s distinctness clause is genuinely violated. -/
theorem ppRelease_aliased_fixup_violates_dSafe :
    ¬ ((47 : Nat) + (1 + 0) ≠ 47 + 1) := by omega

/-! ## §4. ★★★★★ TWO MORE COLUMNS, ∀ LAYOUT

§1 did the paper's `mx_rz` release.  §4 adds the two other gadgets whose wire conditions are
self-contained: the power-product BUILD (the release's forward twin) and `mxDescending` (the
X-basis measure-and-clear sweep, which is `gLoop3Step`'s limb 5). -/

/-- `powerProduct`, inlined at symbolic arguments. -/
def ppBuild : Circ :=
  inl "powerProduct" [GExpr.var "k", GExpr.var "addrBase", GExpr.var "ppBase"] 1

/-- ★★★ ANCHOR — the shipped body, not a transcription. -/
theorem ppBuild_is_envD :
    ppBuild =
      Circ.seq (Circ.X (GExpr.var "ppBase"))
        (Circ.seq
          (Circ.CX (GExpr.var "addrBase") (GExpr.add (GExpr.var "ppBase") (GExpr.lit 1)))
          (Circ.forRange "i" (GExpr.lit 1) (GExpr.var "k")
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.var "addrBase") (GExpr.var "i"))
                (GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))))
              (Circ.forRange "S" (GExpr.lit 1) (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))
                (Circ.CCX (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                  (GExpr.add (GExpr.var "addrBase") (GExpr.var "i"))
                  (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                    (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))))))) := rfl

/-- ★★★★★ **`powerProduct`'s WIRE CONDITIONS, ∀ LAYOUT.**

The same three band hypotheses as the release, plus `0 < K`.  ⚠ `0 < K` is not decoration: at
`K = 0` the gadget still emits `CX addrBase (ppBase + 1)`, whose target is OUTSIDE a product
register of size `2 ^ 0 = 1`.  `ppBuild_needs_positive_width` is the control. -/
theorem ppBuild_dSafe (dim off K A P : Nat) (aenv : ArrEnv)
    (hd : 0 < dim) (hK : 0 < K)
    (hpp : off + P + 2 ^ K ≤ dim)
    (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P) :
    dSafe dim off ppBuild (envOf K A P) aenv := by
  rw [ppBuild_is_envD]
  have hpow : ∀ i, i < K → 2 ^ i * 2 ≤ 2 ^ K := by
    intro i hi
    calc 2 ^ i * 2 = 2 ^ (i + 1) := by rw [pow_succ]
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
  have h2K : 2 ≤ 2 ^ K := by
    calc (2 : Nat) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_)
  · show off + P < dim
    omega
  · -- `CX addrBase (ppBase+1)` — the free singleton copy for address bit 0
    refine ⟨?_, ?_, ?_⟩
    · show off + A < dim
      omega
    · show off + (P + 1) < dim
      omega
    · show A ≠ P + 1
      omega
  · -- one free copy plus one AND layer per remaining address bit
    refine dSafe_forRange_of hd (fun i hi => ?_)
    have hiK : 1 + i < K := by
      have : i < K - 1 := hi
      omega
    have h2 := hpow (1 + i) hiK
    have hpos : 0 < 2 ^ (1 + i) := Nat.two_pow_pos _
    refine dSafe_seq_of rfl rfl rfl ?_ ?_
    · refine ⟨?_, ?_, ?_⟩
      · show off + (A + (1 + i)) < dim
        omega
      · show off + (P + 2 ^ (1 + i)) < dim
        omega
      · show A + (1 + i) ≠ P + 2 ^ (1 + i)
        omega
    · refine dSafe_forRange_of hd (fun s hs => ?_)
      have hs' : 1 + s < 2 ^ (1 + i) := by
        have : s < 2 ^ (1 + i) - 1 := hs
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show off + (P + (1 + s)) < dim
        omega
      · show off + (A + (1 + i)) < dim
        omega
      · show off + (P + (1 + s) + 2 ^ (1 + i)) < dim
        omega
      · show P + (1 + s) ≠ A + (1 + i)
        omega
      · show P + (1 + s) ≠ P + (1 + s) + 2 ^ (1 + i)
        omega
      · show A + (1 + i) ≠ P + (1 + s) + 2 ^ (1 + i)
        omega

/-- ★★★★★ **THE BUILD'S CHANNEL, ∀ LAYOUT.** -/
theorem ppBuild_dFrag : dFrag ppBuild = true := by rfl

theorem ppBuild_channel (dim off K A P : Nat) (aenv : ArrEnv)
    (hd : 0 < dim) (hK : 0 < K)
    (hpp : off + P + 2 ^ K ≤ dim)
    (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim, ppBuild.toBaseCom aenv dim (envOf K A P) off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim (dSem aenv off ppBuild (envOf K A P) f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim hd ppBuild ppBuild_dFrag aenv (envOf K A P) off
      (ppBuild_dSafe dim off K A P aenv hd hK hpp haddr hdisj)
  exact ⟨C, hC, hv f⟩

/-- ⚠★★★★ THE `0 < K` CONTROL, ATTRIBUTABLE.  At `K = 0` the product register is ONE wire, `[P,P+1)`,
and the gadget's second gate targets `P + 1` — one past the end.  So the hypothesis is doing work,
and dropping it would make the theorem false rather than merely weaker. -/
theorem ppBuild_needs_positive_width :
    ¬ (0 + (7 : Nat) + 1 < 0 + 7 + 2 ^ 0) := by omega

/-! ### `mxDescending` — the X-basis measure-and-clear sweep (`gLoop3Step` limb 5) -/

/-- The environment `mxDescending` binds. -/
def envM (W B sigma : Nat) : VarEnv := [("W", W), ("base", B), ("stride", sigma)]

/-- `mxDescending`, inlined at symbolic arguments. -/
def mxSweep : Circ :=
  inl "mxDescending" [GExpr.var "W", GExpr.var "base", GExpr.var "stride"] 1

/-- ★★★ ANCHOR.  ★ Note the body IS the `isMx` cell, so `dSafe_mx` applies directly — this gadget
is the reason that recogniser exists.

⚠ CORRECTED AGAINST THE SOURCE: this is a `forRange` with a DESCENDING INDEX EXPRESSION
`base + stride · ((W−1) − k)`, not a `forRangeDown`.  Both sweep the band back to front, and they are
NOT interchangeable terms — the first guess (`forRangeDown` with index `stride · k`) fails `rfl`
against the frozen body.  Which is exactly what an anchor is for. -/
theorem mxSweep_is_envD :
    mxSweep =
      Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W")
        (Circ.seq
          (Circ.H (GExpr.add (GExpr.var "base")
            (GExpr.mul (GExpr.var "stride")
              (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))
          (Circ.mz (GExpr.add (GExpr.var "base")
            (GExpr.mul (GExpr.var "stride")
              (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))) := rfl

/-- ★★★★★ **THE X-BASIS RELEASE SWEEP'S WIRE CONDITIONS, ∀ LAYOUT.**

One hypothesis, and it is the honest one: every wire of the strided band must fit.  ⚠ Stated as a
BOUNDED `∀ m, m < W` rather than an interval, because the band is STRIDED — an interval bound would
be the wrong shape for it, and at `stride = 0` would silently alias every cell onto one wire. -/
theorem mxSweep_dSafe (dim off W B sigma : Nat) (aenv : ArrEnv) (hd : 0 < dim)
    (hband : ∀ m, m < W → off + (B + sigma * m) < dim) :
    dSafe dim off mxSweep (envM W B sigma) aenv := by
  rw [mxSweep_is_envD]
  refine dSafe_forRange_of hd (fun k hk => ?_)
  have hkW : k < W := by
    have : k < W - 0 := hk
    omega
  refine dSafe_mx dim off _ _ _ ?_
  show off + (B + sigma * (W - 1 - (0 + k))) < dim
  exact hband _ (by omega)

theorem mxSweep_dFrag : dFrag mxSweep = true := by rfl

/-- ★★★★★ **THE SWEEP'S CHANNEL, ∀ LAYOUT.** -/
theorem mxSweep_channel (dim off W B sigma : Nat) (aenv : ArrEnv) (hd : 0 < dim)
    (hband : ∀ m, m < W → off + (B + sigma * m) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, mxSweep.toBaseCom aenv dim (envM W B sigma) off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim (dSem aenv off mxSweep (envM W B sigma) f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim hd mxSweep mxSweep_dFrag aenv (envM W B sigma) off
      (mxSweep_dSafe dim off W B sigma aenv hd hband)
  exact ⟨C, hC, hv f⟩

/-- ★★ INHABITED at `gLoop3Step`'s limb-5 arguments: the helper band `⟨111, ell+1 = 5, stride 3⟩`
inside `cfg3`'s 129 wires. -/
theorem mxSweep_dSafe_at_cfg3_helper (aenv : ArrEnv) :
    dSafe 129 0 mxSweep (envM 5 111 3) aenv :=
  mxSweep_dSafe 129 0 5 111 3 aenv (by omega) (fun m hm => by omega)

/-! ## §7. ★★★★★ THE NAME-GENERIC REDESIGN — and the composition it unblocks

§1 and §4 state each gadget at the variable names IT declares (`var "k"`, `var "addrBase"`, …).
That is enough to talk about the gadget ALONE and useless for talking about a CALLER, because
`Circ.expand` inlines by textual substitution: inside `lookupPP` the same `powerProduct` body has
`a` where `k` was, and inside `gLoop3Step` it has the expression `2 * w3`.

★ §7 restates the same gadgets at ARBITRARY argument expressions.  `…On` takes the arguments as
`GExpr`s, so one lemma covers every caller — with `AvoidsVar` (`CircMzFragment` §7e) as the
non-capture side condition, discharged by `simp` at any concrete call site.

⚠ THE PAYOFF IS `lookup_factors`: the shipped `lookupPP`, inlined, LITERALLY factors through the
two name-generic sub-gadgets at the arguments it passes — by `rfl`.  That equation is what a
limb-by-limb assembly needs and what the name-pinned form could not provide. -/

/-- `powerProduct`'s body at ARBITRARY argument expressions. -/
def ppBuildOn (kE aE pE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "powerProduct" [kE, aE, pE])

/-- `powerProductRelease`'s body at ARBITRARY argument expressions. -/
def ppReleaseOn (kE aE pE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "powerProductRelease" [kE, aE, pE])

/-- ★★★★★ **THE COMPOSITION EQUATION.**  The shipped `lookupPP`, inlined two levels, factors
through its two sub-gadgets at the arguments it passes them.  ⚠ This is the theorem the whole
redesign exists for: with the name-PINNED form it is not even statable. -/
theorem lookup_factors (aE WE addrE ppE posE strideE tOffE : GExpr) :
    Circ.expand envD 2 (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE])
      = Circ.seq (ppBuildOn aE addrE ppE)
          (Circ.seq
            (Circ.forRange "S" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) aE)
              (Circ.forRange "jOut" (GExpr.lit 0) WE
                (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add tOffE (GExpr.var "S")))
                    (GExpr.var "jOut"))
                  (Circ.CX (GExpr.add ppE (GExpr.var "S"))
                    (GExpr.add posE (GExpr.mul strideE (GExpr.var "jOut"))))
                  Circ.skip)))
            (ppReleaseOn aE addrE ppE)) := rfl

/-- The release body, spelled out — the shape the `dSafe` proof matches on. -/
theorem ppReleaseOn_shape (kE aE pE : GExpr) :
    ppReleaseOn kE aE pE =
      Circ.seq
        (Circ.forRangeDown "i" kE
          (Circ.forRange "S" (GExpr.lit 1) (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))
            (mxRzCell
              (GExpr.add (GExpr.add pE (GExpr.var "S")) (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
              (Circ.CZ (GExpr.add pE (GExpr.var "S")) (GExpr.add aE (GExpr.var "i"))))))
        (Circ.seq
          (Circ.forRange "i" (GExpr.lit 0) kE
            (Circ.CX (GExpr.add aE (GExpr.var "i"))
              (GExpr.add pE (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))))
          (Circ.X pE)) := rfl

/-- ★★★★★ **THE RELEASE'S WIRE CONDITIONS, NAME-GENERIC.**

Same three band hypotheses as §1, but now about the VALUES of arbitrary argument expressions, with
`AvoidsVar` guaranteeing the callee's binders `i` and `S` cannot capture them. -/
theorem ppReleaseOn_dSafe (dim off K A P : Nat) (kE aE pE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hkv : kE.eval env aenv = K) (hav : aE.eval env aenv = A) (hpv : pE.eval env aenv = P)
    (hai : AvoidsVar aE "i") (has : AvoidsVar aE "S")
    (hpi : AvoidsVar pE "i") (hps : AvoidsVar pE "S")
    (hd : 0 < dim)
    (hpp : off + P + 2 ^ K ≤ dim)
    (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P) :
    dSafe dim off (ppReleaseOn kE aE pE) env aenv := by
  rw [ppReleaseOn_shape]
  have hpow : ∀ i, i < K → 2 ^ i * 2 ≤ 2 ^ K := by
    intro i hi
    calc 2 ^ i * 2 = 2 ^ (i + 1) := by rw [pow_succ]
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
  -- the two arguments survive the callee's binders
  have hA2 : ∀ u v : Nat, aE.eval (("S", u) :: ("i", v) :: env) aenv = A := by
    intro u v; rw [eval_cons2_of_avoids aE hai has env aenv u v, hav]
  have hP2 : ∀ u v : Nat, pE.eval (("S", u) :: ("i", v) :: env) aenv = P := by
    intro u v; rw [eval_cons2_of_avoids pE hpi hps env aenv u v, hpv]
  have hA1 : ∀ v : Nat, aE.eval (("i", v) :: env) aenv = A := by
    intro v; rw [eval_cons_of_avoids aE hai env aenv v, hav]
  have hP1 : ∀ v : Nat, pE.eval (("i", v) :: env) aenv = P := by
    intro v; rw [eval_cons_of_avoids pE hpi env aenv v, hpv]
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_)
  · refine dSafe_forRangeDown_of hd (fun i hi => ?_)
    have hiK : i < K := by rw [hkv] at hi; exact hi
    have h2 := hpow i hiK
    refine dSafe_forRange_of hd (fun s hs => ?_)
    have hs' : 1 + s < 2 ^ i := by
      have hlt : s < 2 ^ i - 1 := by simpa [GExpr.eval] using hs
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      omega
    refine dSafe_mxRz dim off _ _ _ _ ?_ ?_
    · simp [GExpr.eval, hP2, hA2]
      omega
    · refine ⟨?_, ?_, ?_⟩
      · simp [GExpr.eval, hP2, hA2]; omega
      · simp [GExpr.eval, hP2, hA2]; omega
      · simp [GExpr.eval, hP2, hA2]; omega
  · refine dSafe_forRange_of hd (fun i hi => ?_)
    have hiK : i < K := by
      have h0 : i < GExpr.eval env aenv kE - GExpr.eval env aenv (GExpr.lit 0) := hi
      simp only [GExpr.eval, hkv] at h0
      omega
    have h2 := hpow i hiK
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    refine ⟨?_, ?_, ?_⟩
    · simp [GExpr.eval, hA1, hP1]; omega
    · simp [GExpr.eval, hA1, hP1]; omega
    · simp [GExpr.eval, hA1, hP1]; omega
  · have hposK : 0 < 2 ^ K := Nat.two_pow_pos K
    show off + pE.eval env aenv < dim
    omega

/-- ★★ The name-generic form SUBSUMES §1: instantiate the arguments at the gadget's own parameter
names and the earlier statement comes back.  (Kept so the redesign is visibly a generalisation and
not a parallel development.) -/
theorem ppReleaseOn_subsumes_ppRelease (dim off K A P : Nat) (aenv : ArrEnv)
    (hd : 0 < dim) (hpp : off + P + 2 ^ K ≤ dim) (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P) :
    dSafe dim off ppRelease (envOf K A P) aenv :=
  ppReleaseOn_dSafe dim off K A P (GExpr.var "k") (GExpr.var "addrBase") (GExpr.var "ppBase")
    (envOf K A P) aenv rfl rfl rfl
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    hd hpp haddr hdisj

/-- The build body, spelled out — the shape the `dSafe` proof matches on. -/
theorem ppBuildOn_shape (kE aE pE : GExpr) :
    ppBuildOn kE aE pE =
      Circ.seq (Circ.X pE)
        (Circ.seq (Circ.CX aE (GExpr.add pE (GExpr.lit 1)))
          (Circ.forRange "i" (GExpr.lit 1) kE
            (Circ.seq
              (Circ.CX (GExpr.add aE (GExpr.var "i"))
                (GExpr.add pE (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))))
              (Circ.forRange "S" (GExpr.lit 1) (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))
                (Circ.CCX (GExpr.add pE (GExpr.var "S")) (GExpr.add aE (GExpr.var "i"))
                  (GExpr.add (GExpr.add pE (GExpr.var "S"))
                    (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))))))) := rfl

/-- ★★★★★ **THE BUILD'S WIRE CONDITIONS, NAME-GENERIC.** -/
theorem ppBuildOn_dSafe (dim off K A P : Nat) (kE aE pE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hkv : kE.eval env aenv = K) (hav : aE.eval env aenv = A) (hpv : pE.eval env aenv = P)
    (hai : AvoidsVar aE "i") (has : AvoidsVar aE "S")
    (hpi : AvoidsVar pE "i") (hps : AvoidsVar pE "S")
    (hd : 0 < dim) (hK : 0 < K)
    (hpp : off + P + 2 ^ K ≤ dim)
    (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P) :
    dSafe dim off (ppBuildOn kE aE pE) env aenv := by
  rw [ppBuildOn_shape]
  have hpow : ∀ i, i < K → 2 ^ i * 2 ≤ 2 ^ K := by
    intro i hi
    calc 2 ^ i * 2 = 2 ^ (i + 1) := by rw [pow_succ]
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
  have h2K : 2 ≤ 2 ^ K := by
    calc (2 : Nat) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
  have hA2 : ∀ u v : Nat, aE.eval (("S", u) :: ("i", v) :: env) aenv = A := by
    intro u v; rw [eval_cons2_of_avoids aE hai has env aenv u v, hav]
  have hP2 : ∀ u v : Nat, pE.eval (("S", u) :: ("i", v) :: env) aenv = P := by
    intro u v; rw [eval_cons2_of_avoids pE hpi hps env aenv u v, hpv]
  have hA1 : ∀ v : Nat, aE.eval (("i", v) :: env) aenv = A := by
    intro v; rw [eval_cons_of_avoids aE hai env aenv v, hav]
  have hP1 : ∀ v : Nat, pE.eval (("i", v) :: env) aenv = P := by
    intro v; rw [eval_cons_of_avoids pE hpi env aenv v, hpv]
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_)
  · show off + pE.eval env aenv < dim
    omega
  · refine ⟨?_, ?_, ?_⟩
    · show off + aE.eval env aenv < dim
      omega
    · simp [GExpr.eval, hpv]; omega
    · simp [GExpr.eval, hav, hpv]; omega
  · refine dSafe_forRange_of hd (fun i hi => ?_)
    have hiK : 1 + i < K := by
      have h0 : i < GExpr.eval env aenv kE - GExpr.eval env aenv (GExpr.lit 1) := hi
      simp only [GExpr.eval, hkv] at h0
      omega
    have h2 := hpow (1 + i) hiK
    have hpos : 0 < 2 ^ (1 + i) := Nat.two_pow_pos _
    refine dSafe_seq_of rfl rfl rfl ?_ ?_
    · refine ⟨?_, ?_, ?_⟩
      · simp [GExpr.eval, hA1, hP1]; omega
      · simp [GExpr.eval, hA1, hP1]; omega
      · simp [GExpr.eval, hA1, hP1]; omega
    · refine dSafe_forRange_of hd (fun s hs => ?_)
      have hs' : 1 + s < 2 ^ (1 + i) := by
        have hlt : s < 2 ^ (1 + i) - 1 := by simpa [GExpr.eval] using hs
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [GExpr.eval, hA2, hP2]; omega
      · simp [GExpr.eval, hA2, hP2]; omega
      · simp [GExpr.eval, hA2, hP2]; omega
      · simp [GExpr.eval, hA2, hP2]; omega
      · simp [GExpr.eval, hA2, hP2]
      · simp [GExpr.eval, hA2, hP2]; omega

/-! ### §7b. ★★★★★ THE PAYOFF — `lookupPP`, ∀ LAYOUT, COMPOSED FROM ITS PARTS

This is what the redesign was for.  `lookup_factors` splits the shipped gadget; `ppBuildOn_dSafe`
and `ppReleaseOn_dSafe` discharge two of the three limbs at the arguments `lookupPP` passes them;
the calculus handles the copy layer between.  Nothing is re-proved. -/

/-- ★★★★★ **THE PAPER'S WINDOWED LOOKUP, ∀ LAYOUT.**

`hout` bounds the OUTPUT band `posBase + posStride·j` (`j < W`); `hsep` separates it from the
product band.  ⚠ `hsep` is an explicit `∀` over the two index ranges rather than an interval
condition, because the output band is STRIDED (`posStride = 3` at every shipped call site) — an
interval bound would be the wrong shape, and at `posStride = 0` would alias the whole band onto one
wire. -/
theorem lookupOn_dSafe (dim off K W A P Q sigma : Nat)
    (aE WE addrE ppE posE strideE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hav : aE.eval env aenv = K) (hWv : WE.eval env aenv = W)
    (haddrv : addrE.eval env aenv = A) (hppv : ppE.eval env aenv = P)
    (hposv : posE.eval env aenv = Q) (hstv : strideE.eval env aenv = sigma)
    (hai : AvoidsVar addrE "i") (has : AvoidsVar addrE "S")
    (hpi : AvoidsVar ppE "i") (hps : AvoidsVar ppE "S") (hpj : AvoidsVar ppE "jOut")
    (hWs : AvoidsVar WE "S")
    (hqs : AvoidsVar posE "S") (hqj : AvoidsVar posE "jOut")
    (hss : AvoidsVar strideE "S") (hsj : AvoidsVar strideE "jOut")
    (hd : 0 < dim) (hK : 0 < K)
    (hpp : off + P + 2 ^ K ≤ dim)
    (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P)
    (hout : ∀ j, j < W → off + (Q + sigma * j) < dim)
    (hsep : ∀ S j, S < 2 ^ K → j < W → P + S ≠ Q + sigma * j) :
    dSafe dim off
      (Circ.expand envD 2 (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE]))
      env aenv := by
  rw [lookup_factors]
  have hP1S : ∀ u : Nat, ppE.eval (("S", u) :: env) aenv = P := by
    intro u; rw [eval_cons_of_avoids ppE hps env aenv u, hppv]
  have hP2S : ∀ u v : Nat, ppE.eval (("jOut", v) :: ("S", u) :: env) aenv = P := by
    intro u v; rw [eval_cons2_of_avoids ppE hps hpj env aenv v u, hppv]
  have hQ2 : ∀ u v : Nat, posE.eval (("jOut", v) :: ("S", u) :: env) aenv = Q := by
    intro u v; rw [eval_cons2_of_avoids posE hqs hqj env aenv v u, hposv]
  have hS2 : ∀ u v : Nat, strideE.eval (("jOut", v) :: ("S", u) :: env) aenv = sigma := by
    intro u v; rw [eval_cons2_of_avoids strideE hss hsj env aenv v u, hstv]
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_)
  · exact ppBuildOn_dSafe dim off K A P aE addrE ppE env aenv hav haddrv hppv hai has hpi hps
      hd hK hpp haddr hdisj
  · -- the `W` table-conditioned copy layers
    refine dSafe_forRange_of hd (fun s hs => ?_)
    have hsK : 0 + s < 2 ^ K := by
      have h0 : s < GExpr.eval env aenv (GExpr.pow (GExpr.lit 2) aE)
          - GExpr.eval env aenv (GExpr.lit 0) := hs
      simp only [GExpr.eval, hav] at h0
      omega
    refine dSafe_forRange_of hd (fun j hj => ?_)
    have hjW : 0 + j < W := by
      have h0 : j < GExpr.eval (("S", GExpr.eval env aenv (GExpr.lit 0) + s) :: env) aenv WE
          - GExpr.eval (("S", GExpr.eval env aenv (GExpr.lit 0) + s) :: env) aenv
              (GExpr.lit 0) := hj
      rw [eval_cons_of_avoids WE hWs env aenv _] at h0
      simp only [GExpr.eval, hWv] at h0
      omega
    refine dSafe_ite_of ?_ ?_
    · refine ⟨?_, ?_, ?_⟩
      · -- the CONTROL is a product-register wire
        simp [GExpr.eval, hP2S, hQ2, hS2]
        omega
      · -- the TARGET is the strided output band
        simp [GExpr.eval, hP2S, hQ2, hS2]
        exact hout j (by omega)
      · -- and the two bands are separated
        simp [GExpr.eval, hP2S, hQ2, hS2]
        exact hsep s j (by omega) (by omega)
    · exact hd
  · exact ppReleaseOn_dSafe dim off K A P aE addrE ppE env aenv hav haddrv hppv hai has hpi hps
      hd hpp haddr hdisj


/-! ### §7c. ★★★★★ THE SYNTACTIC HALF, SYMBOLICALLY — via the `dFrag` calculus

⚠ `dFrag` is `rfl`-decidable at CONCRETE arguments and NOT at symbolic ones: `isMxRz` decides a
`Circ` equality and `DecidableEq GExpr` cannot reduce on an opaque `GExpr` variable.  So these are
ASSEMBLED from `CircMzFragment` §7f rather than computed. -/

theorem ppBuildOn_dFrag (kE aE pE : GExpr) : dFrag (ppBuildOn kE aE pE) = true := by
  rw [ppBuildOn_shape]
  refine dFrag_seq_of rfl rfl rfl (dFrag_X pE)
    (dFrag_seq_of rfl rfl rfl (dFrag_CX _ _) ?_)
  rw [dFrag_forRange_iff]
  refine dFrag_seq_of rfl rfl rfl (dFrag_CX _ _) ?_
  rw [dFrag_forRange_iff]
  exact dFrag_CCX _ _ _

/-- ★ The release's `mx_rz` cell is where the calculus is unavoidable — `dFrag_mxRz` is the leaf. -/
theorem ppReleaseOn_dFrag (kE aE pE : GExpr) : dFrag (ppReleaseOn kE aE pE) = true := by
  rw [ppReleaseOn_shape]
  refine dFrag_seq_of rfl rfl rfl ?_ (dFrag_seq_of rfl rfl rfl ?_ (dFrag_X pE))
  · rw [dFrag_forRangeDown_iff, dFrag_forRange_iff]
    exact dFrag_mxRz _ _ rfl
  · rw [dFrag_forRange_iff]
    exact dFrag_CX _ _

theorem lookupOn_dFrag (aE WE addrE ppE posE strideE tOffE : GExpr) :
    dFrag (Circ.expand envD 2
      (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE])) = true := by
  rw [lookup_factors]
  refine dFrag_seq_of rfl rfl rfl (ppBuildOn_dFrag aE addrE ppE)
    (dFrag_seq_of rfl rfl rfl ?_ (ppReleaseOn_dFrag aE addrE ppE))
  rw [dFrag_forRange_iff, dFrag_forRange_iff]
  exact dFrag_ite_of _ (dFrag_CX _ _) dFrag_skip

/-- ★★★★★ **THE PAPER'S WINDOWED LOOKUP — CHANNEL, ∀ LAYOUT.**

The end state of the name-generic route.  For ANY device width, offset, address width, output-band
placement and stride satisfying the band hypotheses, the frozen `lookupPP` lowers and its density
channel on a computational basis state is exactly its `dSem` semantics.

★ Assembled with nothing gadget-specific: `lookup_factors` splits the shipped body, the two
`…On_dSafe`/`…On_dFrag` pairs discharge two limbs AT THE ARGUMENTS `lookupPP` PASSES THEM — which is
exactly what the name-pinned form could not do — and the two calculi do the rest. -/
theorem lookupOn_channel (dim off K W A P Q sigma : Nat)
    (aE WE addrE ppE posE strideE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hav : aE.eval env aenv = K) (hWv : WE.eval env aenv = W)
    (haddrv : addrE.eval env aenv = A) (hppv : ppE.eval env aenv = P)
    (hposv : posE.eval env aenv = Q) (hstv : strideE.eval env aenv = sigma)
    (hai : AvoidsVar addrE "i") (has : AvoidsVar addrE "S")
    (hpi : AvoidsVar ppE "i") (hps : AvoidsVar ppE "S") (hpj : AvoidsVar ppE "jOut")
    (hWs : AvoidsVar WE "S")
    (hqs : AvoidsVar posE "S") (hqj : AvoidsVar posE "jOut")
    (hss : AvoidsVar strideE "S") (hsj : AvoidsVar strideE "jOut")
    (hd : 0 < dim) (hK : 0 < K)
    (hpp : off + P + 2 ^ K ≤ dim) (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P)
    (hout : ∀ j, j < W → off + (Q + sigma * j) < dim)
    (hsep : ∀ S j, S < 2 ^ K → j < W → P + S ≠ Q + sigma * j)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (Circ.expand envD 2
          (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE])).toBaseCom
          aenv dim env off = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (dSem aenv off
            (Circ.expand envD 2
              (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE])) env f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim hd _ (lookupOn_dFrag aE WE addrE ppE posE strideE tOffE) aenv env off
      (lookupOn_dSafe dim off K W A P Q sigma aE WE addrE ppE posE strideE tOffE env aenv
        hav hWv haddrv hppv hposv hstv hai has hpi hps hpj hWs hqs hqj hss hsj
        hd hK hpp haddr hdisj hout hsep)
  exact ⟨C, hC, hv f⟩

/-! ## §8. ★★★★★ THE STEP GADGETS' OTHER LIMBS, NAME-GENERIC

`lookupPP` (§7) is `gLoop3Step`'s limb 3.  §8 does the limbs that are cascades: `cxCascade`
(limbs 1, 2, 7, 8 — four of the eight) and `mxDescending` (limb 5).  Same pattern throughout:
`…On` at arbitrary argument `GExpr`s, an `_is_envD` anchor by `rfl`, `AvoidsVar` side conditions,
and one BOUNDED per-index band hypothesis. -/

/-- `cxCascade` at ARBITRARY argument expressions.  `gLoop3Step` calls it four times, at two
different (source, target) register pairs. -/
def cxCascadeOn (nE csE cbE tsE tbE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "cxCascade" [nE, csE, cbE, tsE, tbE])

theorem cxCascadeOn_shape (nE csE cbE tsE tbE : GExpr) :
    cxCascadeOn nE csE cbE tsE tbE =
      Circ.forRange "i" (GExpr.lit 0) nE
        (Circ.CX (GExpr.add cbE (GExpr.mul csE (GExpr.var "i")))
          (GExpr.add tbE (GExpr.mul tsE (GExpr.var "i")))) := rfl

/-- ★★★★★ **`cxCascade`'s WIRE CONDITIONS, ∀ LAYOUT.**

`hband` is the whole content and it is BOUNDED by the cascade's own trip count: source wire in
range, target wire in range, and the two DISTINCT.  ⚠ The distinctness clause is not decoration —
a `CX` whose control and target alias is not a copy, and at `cStride = tStride` with equal bases it
would alias at every index. -/
theorem cxCascadeOn_dSafe (dim off N CS CB TS TB : Nat) (nE csE cbE tsE tbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hcsv : csE.eval env aenv = CS) (hcbv : cbE.eval env aenv = CB)
    (htsv : tsE.eval env aenv = TS) (htbv : tbE.eval env aenv = TB)
    (hcsi : AvoidsVar csE "i") (hcbi : AvoidsVar cbE "i")
    (htsi : AvoidsVar tsE "i") (htbi : AvoidsVar tbE "i")
    (hd : 0 < dim)
    (hband : ∀ i, i < N → off + (CB + CS * i) < dim ∧ off + (TB + TS * i) < dim
              ∧ CB + CS * i ≠ TB + TS * i) :
    dSafe dim off (cxCascadeOn nE csE cbE tsE tbE) env aenv := by
  rw [cxCascadeOn_shape]
  have hCS : ∀ v : Nat, csE.eval (("i", v) :: env) aenv = CS := by
    intro v; rw [eval_cons_of_avoids csE hcsi env aenv v, hcsv]
  have hCB : ∀ v : Nat, cbE.eval (("i", v) :: env) aenv = CB := by
    intro v; rw [eval_cons_of_avoids cbE hcbi env aenv v, hcbv]
  have hTS : ∀ v : Nat, tsE.eval (("i", v) :: env) aenv = TS := by
    intro v; rw [eval_cons_of_avoids tsE htsi env aenv v, htsv]
  have hTB : ∀ v : Nat, tbE.eval (("i", v) :: env) aenv = TB := by
    intro v; rw [eval_cons_of_avoids tbE htbi env aenv v, htbv]
  refine dSafe_forRange_of hd (fun i hi => ?_)
  have hiN : i < N := by
    have h0 : i < GExpr.eval env aenv nE - GExpr.eval env aenv (GExpr.lit 0) := hi
    simp only [GExpr.eval, hnv] at h0
    omega
  obtain ⟨hb1, hb2, hb3⟩ := hband i hiN
  refine ⟨?_, ?_, ?_⟩
  · simp [GExpr.eval, hCS, hCB, hTS, hTB]; omega
  · simp [GExpr.eval, hCS, hCB, hTS, hTB]; omega
  · simp [GExpr.eval, hCS, hCB, hTS, hTB]; omega

theorem cxCascadeOn_dFrag (nE csE cbE tsE tbE : GExpr) :
    dFrag (cxCascadeOn nE csE cbE tsE tbE) = true := by
  rw [cxCascadeOn_shape, dFrag_forRange_iff]
  exact dFrag_CX _ _

/-- ★★★★★ **`cxCascade`'s CHANNEL, ∀ LAYOUT.** -/
theorem cxCascadeOn_channel (dim off N CS CB TS TB : Nat) (nE csE cbE tsE tbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hcsv : csE.eval env aenv = CS) (hcbv : cbE.eval env aenv = CB)
    (htsv : tsE.eval env aenv = TS) (htbv : tbE.eval env aenv = TB)
    (hcsi : AvoidsVar csE "i") (hcbi : AvoidsVar cbE "i")
    (htsi : AvoidsVar tsE "i") (htbi : AvoidsVar tbE "i")
    (hd : 0 < dim)
    (hband : ∀ i, i < N → off + (CB + CS * i) < dim ∧ off + (TB + TS * i) < dim
              ∧ CB + CS * i ≠ TB + TS * i)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim, (cxCascadeOn nE csE cbE tsE tbE).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (dSem aenv off (cxCascadeOn nE csE cbE tsE tbE) env f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim hd _ (cxCascadeOn_dFrag nE csE cbE tsE tbE) aenv env off
      (cxCascadeOn_dSafe dim off N CS CB TS TB nE csE cbE tsE tbE env aenv
        hnv hcsv hcbv htsv htbv hcsi hcbi htsi htbi hd hband)
  exact ⟨C, hC, hv f⟩

/-! ### `mxDescending`, name-generic — `gLoop3Step` limb 5 -/

/-- `mxDescending` at ARBITRARY argument expressions. -/
def mxSweepOn (WE bE sE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "mxDescending" [WE, bE, sE])

/-- ⚠ A `forRange` with a DESCENDING INDEX EXPRESSION `base + stride·((W−1)−k)`, not a
`forRangeDown`.  The anchor is what catches that. -/
theorem mxSweepOn_shape (WE bE sE : GExpr) :
    mxSweepOn WE bE sE =
      Circ.forRange "k" (GExpr.lit 0) WE
        (Circ.seq
          (Circ.H (GExpr.add bE
            (GExpr.mul sE (GExpr.sub (GExpr.sub WE (GExpr.lit 1)) (GExpr.var "k")))))
          (Circ.mz (GExpr.add bE
            (GExpr.mul sE (GExpr.sub (GExpr.sub WE (GExpr.lit 1)) (GExpr.var "k")))))) := rfl

/-- ★★★★★ **THE X-BASIS RELEASE SWEEP'S WIRE CONDITIONS, ∀ LAYOUT.**  ⚠ `WE` needs `AvoidsVar` too:
it appears INSIDE the body, in the descending index expression. -/
theorem mxSweepOn_dSafe (dim off W B S : Nat) (WE bE sE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hWv : WE.eval env aenv = W) (hbv : bE.eval env aenv = B) (hsv : sE.eval env aenv = S)
    (hWk : AvoidsVar WE "k") (hbk : AvoidsVar bE "k") (hsk : AvoidsVar sE "k")
    (hd : 0 < dim)
    (hband : ∀ m, m < W → off + (B + S * m) < dim) :
    dSafe dim off (mxSweepOn WE bE sE) env aenv := by
  rw [mxSweepOn_shape]
  have hW1 : ∀ v : Nat, WE.eval (("k", v) :: env) aenv = W := by
    intro v; rw [eval_cons_of_avoids WE hWk env aenv v, hWv]
  have hB1 : ∀ v : Nat, bE.eval (("k", v) :: env) aenv = B := by
    intro v; rw [eval_cons_of_avoids bE hbk env aenv v, hbv]
  have hS1 : ∀ v : Nat, sE.eval (("k", v) :: env) aenv = S := by
    intro v; rw [eval_cons_of_avoids sE hsk env aenv v, hsv]
  refine dSafe_forRange_of hd (fun k hk => ?_)
  have hkW : k < W := by
    have h0 : k < GExpr.eval env aenv WE - GExpr.eval env aenv (GExpr.lit 0) := hk
    simp only [GExpr.eval, hWv] at h0
    omega
  refine dSafe_mx dim off _ _ _ ?_
  simp only [GExpr.eval, hW1, hB1, hS1]
  exact hband _ (by omega)

theorem mxSweepOn_dFrag (WE bE sE : GExpr) : dFrag (mxSweepOn WE bE sE) = true := by
  rw [mxSweepOn_shape, dFrag_forRange_iff]
  exact dFrag_mx _

/-- ★★★★★ **THE SWEEP'S CHANNEL, ∀ LAYOUT.** -/
theorem mxSweepOn_channel (dim off W B S : Nat) (WE bE sE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hWv : WE.eval env aenv = W) (hbv : bE.eval env aenv = B) (hsv : sE.eval env aenv = S)
    (hWk : AvoidsVar WE "k") (hbk : AvoidsVar bE "k") (hsk : AvoidsVar sE "k")
    (hd : 0 < dim) (hband : ∀ m, m < W → off + (B + S * m) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (mxSweepOn WE bE sE).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim (dSem aenv off (mxSweepOn WE bE sE) env f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim hd _ (mxSweepOn_dFrag WE bE sE) aenv env off
      (mxSweepOn_dSafe dim off W B S WE bE sE env aenv hWv hbv hsv hWk hbk hsk hd hband)
  exact ⟨C, hC, hv f⟩

/-! ### ⚠ COVERAGE OF `gLoop3Step`'s EIGHT LIMBS, at this point

| limb | gadget | ∀-layout |
|---|---|---|
| 1, 2, 7, 8 | `cxCascade` | ✅ `cxCascadeOn_channel` (§8) |
| 3 | `lookupPP` | ✅ `lookupOn_channel` (§7) |
| 5 | `mxDescending` | ✅ `mxSweepOn_channel` (§8) |
| 4 | `embed helpBase (gidneyModAddSub)` | ✅ `modAddSubOn_channel` (§9d) |
| 6 | `embed helpBase (gidneyModAddBack)` | ✅ `modAddBackOn_channel` (§9e) |

⇒ ALL EIGHT.  §10's `gLoop3Step_factors` then splits the shipped body, and §10b assembles them. -/

/-! ## §9. ★★★★★ THE KEYSTONE ADDER, ∀ LAYOUT — `gLoop3Step` limbs 4 and 6

The two limbs §8 left open are `embed helpBase (gidneyModAddSub …)` (limb 4, §9d) and
`embed helpBase (gidneyModAddBack …)` (limb 6, §9e).

⚠ They are NOT the same shape: limb 4 IS `gidneyAddNoCarry`, while limb 6 is
`CX ; conditionalAddPNC ; H ; mz` — it CONTAINS an adder but also a masked load/unload and an
X-basis release tail.  §9 builds the adder family they share; §9e adds limb 6's extra pieces.

What both do share is the STRIDE-3 FRAME: every wire is `3·i + c` with `c ∈ {0,1,2}`, so ONE band
hypothesis

    hband : ∀ i, i ≤ N → off + (3 * i + 2) < dim

covers the whole family, and every distinctness obligation is then arithmetic.

⚠ **AND ONE HYPOTHESIS IS FORCED BY AN ALIAS, NOT BY TIDINESS.**  `gidneyInterior i` contains
`CX (3(i−1)+2) (3i+2)`.  At `i = 0` truncated subtraction makes `3(0−1)+2 = 2 = 3·0+2`, so the
control and target COINCIDE — the gate is `CX 2 2`, which is not a CNOT at all.  `0 < i` is
therefore a real precondition, and it is exactly why the shipped `gidneyForwardProp` guards the
interior step with `ite (nz i)`.  `gidneyInteriorOn_aliases_at_zero` is the control. -/

/-- `gidneyFirst` — the `i = 0` step.  No parameters, so no `AvoidsVar` obligations. -/
def gidneyFirstOn : Circ := Circ.expand envD 1 (Circ.call "gidneyFirst" [])

theorem gidneyFirstOn_shape :
    gidneyFirstOn =
      Circ.seq (Circ.seq (Circ.CCX (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit 2))
        (Circ.CX (GExpr.lit 2) (GExpr.lit 3))) (Circ.CX (GExpr.lit 2) (GExpr.lit 4)) := rfl

theorem gidneyFirstOn_dSafe (dim off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hb : off + 4 < dim) : dSafe dim off gidneyFirstOn env aenv := by
  rw [gidneyFirstOn_shape]
  refine dSafe_seq_of rfl rfl rfl (dSafe_seq_of rfl rfl rfl ?_ ?_) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp [GExpr.eval]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval]) <;> omega

theorem gidneyFirstOn_dFrag : dFrag gidneyFirstOn = true := by
  rw [gidneyFirstOn_shape]
  exact dFrag_seq_of rfl rfl rfl
    (dFrag_seq_of rfl rfl rfl (dFrag_CCX _ _ _) (dFrag_CX _ _)) (dFrag_CX _ _)

/-- `gidneyInterior` at an ARBITRARY index expression. -/
def gidneyInteriorOn (iE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "gidneyInterior" [iE])

theorem gidneyInteriorOn_shape (iE : GExpr) :
    gidneyInteriorOn iE =
      Circ.seq
        (Circ.seq
          (Circ.seq
            (Circ.CCX (GExpr.mul (GExpr.lit 3) iE)
              (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 1))
              (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2)))
            (Circ.CX
              (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.sub iE (GExpr.lit 1))) (GExpr.lit 2))
              (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2))))
          (Circ.CX (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2))
            (GExpr.mul (GExpr.lit 3) (GExpr.add iE (GExpr.lit 1)))))
        (Circ.CX (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2))
          (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add iE (GExpr.lit 1))) (GExpr.lit 1))) := rfl

/-- ★★★★★ `gidneyInterior`'s wire conditions.  ⚠ `hi0 : 0 < I` is FORCED — see the alias note. -/
theorem gidneyInteriorOn_dSafe (dim off I : Nat) (iE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hiv : iE.eval env aenv = I) (hi0 : 0 < I)
    (hb : off + (3 * (I + 1) + 1) < dim) :
    dSafe dim off (gidneyInteriorOn iE) env aenv := by
  rw [gidneyInteriorOn_shape]
  refine dSafe_seq_of rfl rfl rfl
    (dSafe_seq_of rfl rfl rfl (dSafe_seq_of rfl rfl rfl ?_ ?_) ?_) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega

theorem gidneyInteriorOn_dFrag (iE : GExpr) : dFrag (gidneyInteriorOn iE) = true := by
  rw [gidneyInteriorOn_shape]
  exact dFrag_seq_of rfl rfl rfl
    (dFrag_seq_of rfl rfl rfl
      (dFrag_seq_of rfl rfl rfl (dFrag_CCX _ _ _) (dFrag_CX _ _)) (dFrag_CX _ _)) (dFrag_CX _ _)

/-- ⚠★★★★★ THE ALIAS, EXHIBITED.  At `I = 0` the interior step's second gate has control =
target, because `3·(0−1)+2 = 2 = 3·0+2` under truncated subtraction.  So `0 < I` is not a
convenience: without it the gate is not a CNOT, and `dSafe`'s distinctness clause is FALSE. -/
theorem gidneyInteriorOn_aliases_at_zero :
    3 * (0 - 1) + 2 = 3 * 0 + 2 := by omega

/-- `finalCxCascade` at an arbitrary width. -/
def finalCxCascadeOn (nE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "finalCxCascade" [nE])

theorem finalCxCascadeOn_shape (nE : GExpr) :
    finalCxCascadeOn nE =
      Circ.forRange "i" (GExpr.lit 0) nE
        (Circ.CX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
          (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))) := rfl

theorem finalCxCascadeOn_dSafe (dim off N : Nat) (nE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hd : 0 < dim)
    (hband : ∀ i, i < N → off + (3 * i + 1) < dim) :
    dSafe dim off (finalCxCascadeOn nE) env aenv := by
  rw [finalCxCascadeOn_shape]
  refine dSafe_forRange_of hd (fun i hi => ?_)
  have hiN : i < N := by
    have h0 : i < GExpr.eval env aenv nE - GExpr.eval env aenv (GExpr.lit 0) := hi
    simp only [GExpr.eval, hnv] at h0
    omega
  have hb := hband i hiN
  refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval]) <;> omega

theorem finalCxCascadeOn_dFrag (nE : GExpr) : dFrag (finalCxCascadeOn nE) = true := by
  rw [finalCxCascadeOn_shape, dFrag_forRange_iff]
  exact dFrag_CX _ _

/-- `gidneyMeasFirstRev` — three fixed wires plus a release. -/
def gidneyMeasFirstRevOn (cbE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "gidneyMeasFirstRev" [cbE])

theorem gidneyMeasFirstRevOn_shape (cbE : GExpr) :
    gidneyMeasFirstRevOn cbE =
      Circ.seq (Circ.CX (GExpr.lit 2) (GExpr.lit 4))
        (Circ.seq (Circ.CX (GExpr.lit 2) (GExpr.lit 3)) (Circ.mz (GExpr.lit 2))) := rfl

theorem gidneyMeasFirstRevOn_dSafe (dim off : Nat) (cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hb : off + 4 < dim) : dSafe dim off (gidneyMeasFirstRevOn cbE) env aenv := by
  rw [gidneyMeasFirstRevOn_shape]
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_)
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval]) <;> omega
  · exact dSafe_mz dim off _ _ _ (by (try simp [GExpr.eval]); omega)

theorem gidneyMeasFirstRevOn_dFrag (cbE : GExpr) : dFrag (gidneyMeasFirstRevOn cbE) = true := by
  rw [gidneyMeasFirstRevOn_shape]
  exact dFrag_seq_of rfl rfl rfl (dFrag_CX _ _)
    (dFrag_seq_of rfl rfl rfl (dFrag_CX _ _) (dFrag_mz _))

/-- `gidneyMeasInteriorRev` at an arbitrary index expression. -/
def gidneyMeasInteriorRevOn (iE cbE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "gidneyMeasInteriorRev" [iE, cbE])

theorem gidneyMeasInteriorRevOn_shape (iE cbE : GExpr) :
    gidneyMeasInteriorRevOn iE cbE =
      Circ.seq
        (Circ.CX (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2))
          (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add iE (GExpr.lit 1))) (GExpr.lit 1)))
        (Circ.seq
          (Circ.CX (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2))
            (GExpr.mul (GExpr.lit 3) (GExpr.add iE (GExpr.lit 1))))
          (Circ.seq
            (Circ.CX
              (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.sub iE (GExpr.lit 1))) (GExpr.lit 2))
              (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2)))
            (Circ.mz (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2))))) := rfl

/-- ⚠ Same forced `0 < I` as the interior step, and for the same alias. -/
theorem gidneyMeasInteriorRevOn_dSafe (dim off I : Nat) (iE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hiv : iE.eval env aenv = I) (hi0 : 0 < I)
    (hb : off + (3 * (I + 1) + 1) < dim) :
    dSafe dim off (gidneyMeasInteriorRevOn iE cbE) env aenv := by
  rw [gidneyMeasInteriorRevOn_shape]
  refine dSafe_seq_of rfl rfl rfl ?_
    (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_))
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine dSafe_mz dim off _ _ _ ?_
    (try simp [GExpr.eval, hiv]); omega

theorem gidneyMeasInteriorRevOn_dFrag (iE cbE : GExpr) :
    dFrag (gidneyMeasInteriorRevOn iE cbE) = true := by
  rw [gidneyMeasInteriorRevOn_shape]
  exact dFrag_seq_of rfl rfl rfl (dFrag_CX _ _)
    (dFrag_seq_of rfl rfl rfl (dFrag_CX _ _)
      (dFrag_seq_of rfl rfl rfl (dFrag_CX _ _) (dFrag_mz _)))


/-! ### §9b. ★★★★★ THE FORWARD SWEEP — where the alias condition is DISCHARGED BY THE GUARD

`gidneyForwardProp m` is `forRange i < m. ite (nonzero i) (gidneyInterior i) gidneyFirst`.

★ THIS IS THE PAYOFF OF STATING `dSafe`'s `.ite` ARM AS "ONLY THE TAKEN BRANCH".  The interior step
is UNSAFE at `i = 0` (§9's alias), and the shipped gadget guards it with exactly that predicate.  So
the proof splits on the guard: on the `nonzero` branch the guard itself supplies `0 < i`, and on the
other branch the circuit is `gidneyFirst`, which has no alias.

⇒ A rule that demanded BOTH branches be safe (`dSafe_ite_of`) would be UNPROVABLE here.  The guard
is load-bearing, and the fragment sees that. -/

def fwdPropOn (mE : GExpr) : Circ :=
  Circ.expand envD 2 (Circ.call "gidneyForwardProp" [mE])

theorem fwdPropOn_shape (mE : GExpr) :
    fwdPropOn mE =
      Circ.forRange "i" (GExpr.lit 0) mE
        (Circ.ite (GPred.nonzero (GExpr.var "i"))
          (gidneyInteriorOn (GExpr.var "i")) gidneyFirstOn) := rfl

/-- ★★★★★ **THE FORWARD SWEEP'S WIRE CONDITIONS, ∀ LAYOUT.** -/
theorem fwdPropOn_dSafe (dim off M : Nat) (mE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hmv : mE.eval env aenv = M) (hd : 0 < dim)
    (hband : ∀ i, i < M → off + (3 * (i + 1) + 1) < dim)
    (hfirst : off + 4 < dim) :
    dSafe dim off (fwdPropOn mE) env aenv := by
  rw [fwdPropOn_shape]
  refine dSafe_forRange_of hd (fun i hi => ?_)
  have hiM : i < M := by
    have h0 : i < GExpr.eval env aenv mE - GExpr.eval env aenv (GExpr.lit 0) := hi
    simp only [GExpr.eval, hmv] at h0
    omega
  show (if (GPred.nonzero (GExpr.var "i")).eval
            ((("i", GExpr.eval env aenv (GExpr.lit 0) + i)) :: env) aenv
        then dSafe dim off (gidneyInteriorOn (GExpr.var "i"))
              ((("i", GExpr.eval env aenv (GExpr.lit 0) + i)) :: env) aenv
        else dSafe dim off gidneyFirstOn
              ((("i", GExpr.eval env aenv (GExpr.lit 0) + i)) :: env) aenv)
  by_cases hp : (GPred.nonzero (GExpr.var "i")).eval
      ((("i", GExpr.eval env aenv (GExpr.lit 0) + i)) :: env) aenv = true
  · rw [if_pos hp]
    -- ★ the guard itself supplies `0 < index`, which is exactly the alias condition
    have hidx : GExpr.eval ((("i", GExpr.eval env aenv (GExpr.lit 0) + i)) :: env) aenv
        (GExpr.var "i") = i := by simp [GExpr.eval]
    have hpos : 0 < i := by
      have h' := hp
      simp only [GPred.eval, hidx, bne_iff_ne, ne_eq] at h'
      omega
    exact gidneyInteriorOn_dSafe dim off i (GExpr.var "i") _ aenv hidx hpos (hband i hiM)
  · simp only [Bool.not_eq_true] at hp
    rw [hp]
    simp only [Bool.false_eq_true, if_false]
    exact gidneyFirstOn_dSafe dim off _ aenv hfirst

theorem fwdPropOn_dFrag (mE : GExpr) : dFrag (fwdPropOn mE) = true := by
  rw [fwdPropOn_shape, dFrag_forRange_iff]
  exact dFrag_ite_of _ (gidneyInteriorOn_dFrag _) gidneyFirstOn_dFrag

/-- ⚠★★★★ THE GUARD IS LOAD-BEARING — a control that fails for the right reason.  `dSafe`'s `.ite`
arm constrains only the branch TAKEN; if it demanded both, `fwdPropOn_dSafe` would be FALSE at
`i = 0`, because the interior step aliases there (§9). -/
theorem fwdProp_guard_is_load_bearing :
    (GPred.nonzero (GExpr.var "i")).eval [("i", 0)] [] = false
    ∧ (GPred.nonzero (GExpr.var "i")).eval [("i", 3)] [] = true :=
  ⟨rfl, rfl⟩


/-! ### §9c. ★★★★★ `gidneyAddNoCarry` AND `gidneyModAddSub` — `gLoop3Step` LIMB 4, ∀ LAYOUT

The pieces of §9/§9b compose.  ★ ONE band hypothesis serves the whole adder, because every wire in
the family is `3·i + c` with `c ≤ 2`:

    hband : ∀ i, i ≤ N → off + (3 * i + 2) < dim

⚠ `1 ≤ N` is needed and is not decoration: `gidneyMeasFirstRev` touches wire 4 unconditionally, and
`hband` only reaches it once `N ≥ 1` (`3·1 + 2 = 5 > 4`).

⚠ `AvoidsVar nE "k"` is needed for the SAME reason it was needed in §7: the reverse sweep's index
is `N − 2 − k`, so the width expression is evaluated UNDER the loop's own binder. -/

def addNoCarryOn (nE cbE : GExpr) : Circ :=
  Circ.expand envD 3 (Circ.call "gidneyAddNoCarry" [nE, cbE])

theorem addNoCarryOn_shape (nE cbE : GExpr) :
    addNoCarryOn nE cbE =
      Circ.seq (fwdPropOn (GExpr.sub nE (GExpr.lit 1)))
        (Circ.seq (finalCxCascadeOn nE)
          (Circ.seq
            (Circ.forRange "k" (GExpr.lit 0) (GExpr.sub nE (GExpr.lit 2))
              (gidneyMeasInteriorRevOn
                (GExpr.sub (GExpr.sub nE (GExpr.lit 2)) (GExpr.var "k")) cbE))
            (gidneyMeasFirstRevOn cbE))) := rfl

/-- ★★★★★ **THE MEASURED ADDER'S WIRE CONDITIONS, ∀ LAYOUT.** -/
theorem addNoCarryOn_dSafe (dim off N : Nat) (nE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hnk : AvoidsVar nE "k")
    (hd : 0 < dim) (hN : 1 ≤ N)
    (hband : ∀ i, i ≤ N → off + (3 * i + 2) < dim) :
    dSafe dim off (addNoCarryOn nE cbE) env aenv := by
  rw [addNoCarryOn_shape]
  have hfirst : off + 4 < dim := by have := hband 1 hN; omega
  have hNk : ∀ v : Nat, nE.eval (("k", v) :: env) aenv = N := by
    intro v; rw [eval_cons_of_avoids nE hnk env aenv v, hnv]
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_
    (dSafe_seq_of rfl rfl rfl ?_ ?_))
  · -- the forward carry sweep, at width `N - 1`
    refine fwdPropOn_dSafe dim off (N - 1) _ env aenv (by simp [GExpr.eval, hnv]) hd
      (fun i hi => ?_) hfirst
    have := hband (i + 1) (by omega)
    omega
  · -- the final CX cascade
    refine finalCxCascadeOn_dSafe dim off N nE env aenv hnv hd (fun i hi => ?_)
    have := hband i (by omega)
    omega
  · -- the measured reverse sweep; its index `N - 2 - k` is ≥ 1 throughout, which is exactly the
    -- alias condition `gidneyMeasInteriorRevOn` demands
    refine dSafe_forRange_of hd (fun k hk => ?_)
    have hkb : k < N - 2 := by
      have h0 : k < GExpr.eval env aenv (GExpr.sub nE (GExpr.lit 2))
          - GExpr.eval env aenv (GExpr.lit 0) := hk
      simp only [GExpr.eval, hnv] at h0
      omega
    have hidx : GExpr.eval (("k", GExpr.eval env aenv (GExpr.lit 0) + k) :: env) aenv
        (GExpr.sub (GExpr.sub nE (GExpr.lit 2)) (GExpr.var "k")) = N - 2 - k := by
      simp [GExpr.eval, hNk]
    refine gidneyMeasInteriorRevOn_dSafe dim off (N - 2 - k) _ cbE _ aenv hidx (by omega) ?_
    have := hband (N - 2 - k + 1) (by omega)
    omega
  · exact gidneyMeasFirstRevOn_dSafe dim off cbE _ aenv hfirst

theorem addNoCarryOn_dFrag (nE cbE : GExpr) : dFrag (addNoCarryOn nE cbE) = true := by
  rw [addNoCarryOn_shape]
  refine dFrag_seq_of rfl rfl rfl (fwdPropOn_dFrag _)
    (dFrag_seq_of rfl rfl rfl (finalCxCascadeOn_dFrag _)
      (dFrag_seq_of rfl rfl rfl ?_ (gidneyMeasFirstRevOn_dFrag _)))
  rw [dFrag_forRange_iff]
  exact gidneyMeasInteriorRevOn_dFrag _ _

/-! ### §9d. ★★★★★ LIMB 4 ITSELF -/

/-- `gidneyModAddSub` — the keystone's first half, which `gLoop3Step` calls as limb 4 under
`embed helpBase`. -/
def modAddSubOn (bitsE cbE : GExpr) : Circ :=
  Circ.expand envD 4 (Circ.call "gidneyModAddSub" [bitsE, cbE])

theorem modAddSubOn_shape (bitsE cbE : GExpr) :
    modAddSubOn bitsE cbE = addNoCarryOn (GExpr.add bitsE (GExpr.lit 1)) cbE := rfl

/-- ★★★★★ **`gLoop3Step` LIMB 4's WIRE CONDITIONS, ∀ LAYOUT.**  The keystone runs at width
`bits + 1`, so the band it needs reaches `3(bits+1)+2` — which is exactly the `3(ell+2)` helper
frame `Spec.LoopThreeStepCfg.Valid` provides. -/
theorem modAddSubOn_dSafe (dim off B : Nat) (bitsE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hbv : bitsE.eval env aenv = B) (hbk : AvoidsVar bitsE "k")
    (hd : 0 < dim)
    (hband : ∀ i, i ≤ B + 1 → off + (3 * i + 2) < dim) :
    dSafe dim off (modAddSubOn bitsE cbE) env aenv := by
  rw [modAddSubOn_shape]
  refine addNoCarryOn_dSafe dim off (B + 1) _ cbE env aenv (by simp [GExpr.eval, hbv]) ?_
    hd (by omega) hband
  simpa [AvoidsVar, GExpr.freeVars] using hbk

theorem modAddSubOn_dFrag (bitsE cbE : GExpr) : dFrag (modAddSubOn bitsE cbE) = true := by
  rw [modAddSubOn_shape]; exact addNoCarryOn_dFrag _ _

/-- ★★★★★ **LIMB 4's CHANNEL, ∀ LAYOUT.** -/
theorem modAddSubOn_channel (dim off B : Nat) (bitsE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hbv : bitsE.eval env aenv = B) (hbk : AvoidsVar bitsE "k")
    (hd : 0 < dim)
    (hband : ∀ i, i ≤ B + 1 → off + (3 * i + 2) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (modAddSubOn bitsE cbE).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim (dSem aenv off (modAddSubOn bitsE cbE) env f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim hd _ (modAddSubOn_dFrag bitsE cbE) aenv env off
      (modAddSubOn_dSafe dim off B bitsE cbE env aenv hbv hbk hd hband)
  exact ⟨C, hC, hv f⟩


/-! ### §9e. ★★★★★ `gLoop3Step` LIMB 6 — the gated add-back

`gidneyModAddBack` is `CX (wrap copy) ; conditionalAddPNC ; H ; mz`.  Its tail `H q ⨾ mz q` is
literally the `isMx` cell, so `dSafe_mx` closes it — the same recogniser `mxDescending` needed.

★ `prepMaskedP`'s `ite` is discharged by `dSafe_ite_of` (BOTH branches), not by a case split: its
predicate reads the table constant `p`, which no layout hypothesis constrains.  Contrast
`fwdPropOn` (§9b), where the branch genuinely had to be split because one side is unsafe.  The two
`ite` rules of §7d exist for exactly this distinction. -/

def prepMaskedPOn (WE pE flagE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "prepMaskedP" [WE, pE, flagE])

theorem prepMaskedPOn_shape (WE pE flagE : GExpr) :
    prepMaskedPOn WE pE flagE =
      Circ.forRange "b" (GExpr.lit 0) WE
        (Circ.ite (GPred.testBit pE (GExpr.var "b"))
          (Circ.CX flagE (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip) := rfl

theorem prepMaskedPOn_dSafe (dim off W FLAG : Nat) (WE pE flagE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hWv : WE.eval env aenv = W) (hfv : flagE.eval env aenv = FLAG)
    (hfb : AvoidsVar flagE "b") (hd : 0 < dim)
    (hflag : off + FLAG < dim)
    (hband : ∀ b, b < W → off + 3 * b < dim ∧ FLAG ≠ 3 * b) :
    dSafe dim off (prepMaskedPOn WE pE flagE) env aenv := by
  rw [prepMaskedPOn_shape]
  have hF : ∀ v : Nat, flagE.eval (("b", v) :: env) aenv = FLAG := by
    intro v; rw [eval_cons_of_avoids flagE hfb env aenv v, hfv]
  refine dSafe_forRange_of hd (fun b hb => ?_)
  have hbW : b < W := by
    have h0 : b < GExpr.eval env aenv WE - GExpr.eval env aenv (GExpr.lit 0) := hb
    simp only [GExpr.eval, hWv] at h0
    omega
  obtain ⟨hb1, hb2⟩ := hband b hbW
  refine dSafe_ite_of ?_ hd
  refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hF]) <;> omega

theorem prepMaskedPOn_dFrag (WE pE flagE : GExpr) :
    dFrag (prepMaskedPOn WE pE flagE) = true := by
  rw [prepMaskedPOn_shape, dFrag_forRange_iff]
  exact dFrag_ite_of _ (dFrag_CX _ _) dFrag_skip

def condAddPNCOn (WE flagE pE cbE : GExpr) : Circ :=
  Circ.expand envD 4 (Circ.call "conditionalAddPNC" [WE, flagE, pE, cbE])

theorem condAddPNCOn_shape (WE flagE pE cbE : GExpr) :
    condAddPNCOn WE flagE pE cbE =
      Circ.seq (prepMaskedPOn WE pE flagE)
        (Circ.seq (addNoCarryOn WE cbE) (prepMaskedPOn WE pE flagE)) := rfl

theorem condAddPNCOn_dSafe (dim off W FLAG : Nat) (WE flagE pE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hWv : WE.eval env aenv = W) (hfv : flagE.eval env aenv = FLAG)
    (hfb : AvoidsVar flagE "b") (hWk : AvoidsVar WE "k")
    (hd : 0 < dim) (hW : 1 ≤ W)
    (hflag : off + FLAG < dim)
    (hmask : ∀ b, b < W → off + 3 * b < dim ∧ FLAG ≠ 3 * b)
    (hband : ∀ i, i ≤ W → off + (3 * i + 2) < dim) :
    dSafe dim off (condAddPNCOn WE flagE pE cbE) env aenv := by
  rw [condAddPNCOn_shape]
  have hprep := prepMaskedPOn_dSafe dim off W FLAG WE pE flagE env aenv hWv hfv hfb hd hflag hmask
  exact dSafe_seq_of rfl rfl rfl hprep
    (dSafe_seq_of rfl rfl rfl
      (addNoCarryOn_dSafe dim off W WE cbE env aenv hWv hWk hd hW hband) hprep)

theorem condAddPNCOn_dFrag (WE flagE pE cbE : GExpr) :
    dFrag (condAddPNCOn WE flagE pE cbE) = true := by
  rw [condAddPNCOn_shape]
  exact dFrag_seq_of rfl rfl rfl (prepMaskedPOn_dFrag _ _ _)
    (dFrag_seq_of rfl rfl rfl (addNoCarryOn_dFrag _ _) (prepMaskedPOn_dFrag _ _ _))

/-- `gidneyModAddBack` — `gLoop3Step` limb 6. -/
def modAddBackOn (bitsE pE cbE : GExpr) : Circ :=
  Circ.expand envD 5 (Circ.call "gidneyModAddBack" [bitsE, pE, cbE])

theorem modAddBackOn_shape (bitsE pE cbE : GExpr) :
    modAddBackOn bitsE pE cbE =
      Circ.seq
        (Circ.CX (GExpr.add (GExpr.mul (GExpr.lit 3) bitsE) (GExpr.lit 1))
          (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add bitsE (GExpr.lit 1))) (GExpr.lit 2)))
        (Circ.seq
          (condAddPNCOn (GExpr.add bitsE (GExpr.lit 1))
            (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add bitsE (GExpr.lit 1))) (GExpr.lit 2))
            pE cbE)
          (Circ.seq
            (Circ.H (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add bitsE (GExpr.lit 1)))
              (GExpr.lit 2)))
            (Circ.mz (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add bitsE (GExpr.lit 1)))
              (GExpr.lit 2))))) := rfl

/-- ★★★★★ **`gLoop3Step` LIMB 6's WIRE CONDITIONS, ∀ LAYOUT.** -/
theorem modAddBackOn_dSafe (dim off B : Nat) (bitsE pE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hbv : bitsE.eval env aenv = B) (hbb : AvoidsVar bitsE "b") (hbk : AvoidsVar bitsE "k")
    (hd : 0 < dim)
    (hband : ∀ i, i ≤ B + 1 → off + (3 * i + 2) < dim) :
    dSafe dim off (modAddBackOn bitsE pE cbE) env aenv := by
  rw [modAddBackOn_shape]
  have hflag : off + (3 * (B + 1) + 2) < dim := hband (B + 1) (by omega)
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_)
  · have := hband B (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hbv]) <;> omega
  · refine condAddPNCOn_dSafe dim off (B + 1) (3 * (B + 1) + 2) _ _ pE cbE env aenv
      (by simp [GExpr.eval, hbv]) (by simp [GExpr.eval, hbv]) ?_ ?_ hd (by omega) hflag
      (fun b hb => ?_) hband
    · simpa [AvoidsVar, GExpr.freeVars] using hbb
    · simpa [AvoidsVar, GExpr.freeVars] using hbk
    · have := hband b (by omega)
      exact ⟨by omega, by omega⟩
  · refine dSafe_mx dim off _ _ _ ?_
    simp [GExpr.eval, hbv]
    omega

theorem modAddBackOn_dFrag (bitsE pE cbE : GExpr) :
    dFrag (modAddBackOn bitsE pE cbE) = true := by
  rw [modAddBackOn_shape]
  exact dFrag_seq_of rfl rfl rfl (dFrag_CX _ _)
    (dFrag_seq_of rfl rfl rfl (condAddPNCOn_dFrag _ _ _ _) (dFrag_mx _))

/-- ★★★★★ **LIMB 6's CHANNEL, ∀ LAYOUT.** -/
theorem modAddBackOn_channel (dim off B : Nat) (bitsE pE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hbv : bitsE.eval env aenv = B) (hbb : AvoidsVar bitsE "b") (hbk : AvoidsVar bitsE "k")
    (hd : 0 < dim)
    (hband : ∀ i, i ≤ B + 1 → off + (3 * i + 2) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (modAddBackOn bitsE pE cbE).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim (dSem aenv off (modAddBackOn bitsE pE cbE) env f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim hd _ (modAddBackOn_dFrag bitsE pE cbE) aenv env off
      (modAddBackOn_dSafe dim off B bitsE pE cbE env aenv hbv hbb hbk hd hband)
  exact ⟨C, hC, hv f⟩


/-! ## §10. ★★★★★ `gLoop3Step` ITSELF — the factors equation

Every one of the eight limbs is now ∀-layout (§7–§9e).  §10 is the equation that lets them be
assembled: the shipped `gLoop3Step`, inlined, factors through them at the arguments IT passes.

★ Like `lookup_factors` this is a `rfl`, and like it, it is UNSTATABLE in the name-pinned form —
`gLoop3Step` passes EXPRESSIONS (`2·w3`, `ell+1`, `valAt dlogBase (j·w3)`), not variables.

⚠ FUEL 6, and the `dFrag` pin below certifies it is enough: the deepest limb is `gidneyModAddBack`
(5 passes of its own) plus one for `gLoop3Step`'s own body. -/

/-- `valAt b k` — the shipped stride-3 VALUE wire, `b + 3k + 1` (`Gidney2025Direct.lean:765`). -/
def valAtE (b k : GExpr) : GExpr :=
  GExpr.add b (GExpr.add (GExpr.mul (GExpr.lit 3) k) (GExpr.lit 1))

/-- `gLoop3Step` at ARBITRARY argument expressions. -/
def gLoop3StepOn (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE : GExpr) : Circ :=
  Circ.expand envD 6
    (Circ.call "gLoop3Step"
      [w3E, ellE, modE, dlogE, resE, addrE, ppE, helpE, jE, kE, tOffE, cbE])

/-- ★★★★★ **THE FACTORS EQUATION.**  The shipped step gadget IS the composition of its eight
limbs, at the arguments it passes them — by `rfl`, so this is the frozen AST and not a
re-assembly of it. -/
theorem gLoop3Step_factors (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE : GExpr) :
    gLoop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE =
      Circ.seq
        (cxCascadeOn w3E (GExpr.lit 3) (valAtE dlogE (GExpr.mul jE w3E)) (GExpr.lit 1)
          (GExpr.add addrE w3E))
        (Circ.seq
          (cxCascadeOn w3E (GExpr.lit 3) (valAtE resE (GExpr.mul kE w3E)) (GExpr.lit 1) addrE)
          (Circ.seq
            (Circ.expand envD 2
              (Circ.call "lookupPP"
                [GExpr.mul (GExpr.lit 2) w3E, GExpr.add ellE (GExpr.lit 1), addrE, ppE, helpE,
                 GExpr.lit 3, tOffE]))
            (Circ.seq
              (Circ.embed helpE (modAddSubOn ellE cbE))
              (Circ.seq
                (mxSweepOn (GExpr.add ellE (GExpr.lit 1)) helpE (GExpr.lit 3))
                (Circ.seq
                  (Circ.embed helpE (modAddBackOn ellE modE cbE))
                  (Circ.seq
                    (cxCascadeOn w3E (GExpr.lit 3) (valAtE resE (GExpr.mul kE w3E))
                      (GExpr.lit 1) addrE)
                    (cxCascadeOn w3E (GExpr.lit 3) (valAtE dlogE (GExpr.mul jE w3E))
                      (GExpr.lit 1) (GExpr.add addrE w3E))))))))
      := rfl


/-! ### §10b. ★★★★★ `gLoop3Step`, ∀ LAYOUT — the capstone

Eight limbs, one theorem.  The hypothesis list is long because it is HONEST: every band the gadget
touches gets its own bounded condition, and every argument expression that crosses a callee's binder
carries its `AvoidsVar` obligation.  Nothing is bundled away.

★ The proof is pure assembly — `gLoop3Step_factors` splits the shipped body and each limb's own
∀-layout lemma discharges one piece.  No gadget-specific reasoning appears here at all. -/

theorem gLoop3StepOn_dSafe
    (dim off W3 L AD PP HP : Nat)
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    -- values
    (hw3 : w3E.eval env aenv = W3) (hell : ellE.eval env aenv = L)
    (hadr : addrE.eval env aenv = AD) (hpp : ppE.eval env aenv = PP)
    (hhelp : helpE.eval env aenv = HP)
    -- non-capture, for every argument that crosses a callee binder
    (hw3i : AvoidsVar w3E "i") (hw3S : AvoidsVar w3E "S") (hw3k : AvoidsVar w3E "k")
    (helli : AvoidsVar ellE "b") (hellk : AvoidsVar ellE "k")
    (hellS : AvoidsVar ellE "S")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppj : AvoidsVar ppE "jOut")
    (hhelpS : AvoidsVar helpE "S") (hhelpj : AvoidsVar helpE "jOut")
    (hhelpk : AvoidsVar helpE "k")
    -- the address / product bands (the lookup column)
    (hd : 0 < dim) (hW3 : 0 < 2 * W3)
    (hppcap : off + PP + 2 ^ (2 * W3) ≤ dim)
    (hadcap : off + AD + 2 * W3 ≤ dim)
    (hdisj : PP + 2 ^ (2 * W3) ≤ AD ∨ AD + 2 * W3 ≤ PP)
    (hout : ∀ j, j < L + 1 → off + (HP + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ (2 * W3) → j < L + 1 → PP + S ≠ HP + 3 * j)
    -- the helper band (the keystone adder, at offset `off + HP`)
    (hhelpband : ∀ i, i ≤ L + 1 → off + HP + (3 * i + 2) < dim)
    -- the two address-copy cascades
    (hcas1 : ∀ i, i < W3 →
      off + (dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + W3 + 1 * i) < dim
      ∧ dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1) + 3 * i ≠ AD + W3 + 1 * i)
    (hcas2 : ∀ i, i < W3 →
      off + (resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1) + 3 * i ≠ AD + 1 * i)
    (hcasA1 : AvoidsVar (valAtE dlogE (GExpr.mul jE w3E)) "i")
    (hcasA2 : AvoidsVar (valAtE resE (GExpr.mul kE w3E)) "i") :
    dSafe dim off
      (gLoop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE) env aenv := by
  rw [gLoop3Step_factors]
  -- the four cascades, twice each
  have hc1 : dSafe dim off
      (cxCascadeOn w3E (GExpr.lit 3) (valAtE dlogE (GExpr.mul jE w3E)) (GExpr.lit 1)
        (GExpr.add addrE w3E)) env aenv :=
    cxCascadeOn_dSafe dim off W3 3
      (dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1)) 1 (AD + W3)
      w3E (GExpr.lit 3) (valAtE dlogE (GExpr.mul jE w3E)) (GExpr.lit 1) (GExpr.add addrE w3E)
      env aenv hw3 rfl
      (by simp [valAtE, GExpr.eval, hw3]) rfl (by simp [GExpr.eval, hadr, hw3])
      (by simp [AvoidsVar, GExpr.freeVars]) hcasA1 (by simp [AvoidsVar, GExpr.freeVars])
      (by simpa [AvoidsVar, GExpr.freeVars] using ⟨hadri, hw3i⟩) hd hcas1
  have hc2 : dSafe dim off
      (cxCascadeOn w3E (GExpr.lit 3) (valAtE resE (GExpr.mul kE w3E)) (GExpr.lit 1) addrE)
      env aenv :=
    cxCascadeOn_dSafe dim off W3 3
      (resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1)) 1 AD
      w3E (GExpr.lit 3) (valAtE resE (GExpr.mul kE w3E)) (GExpr.lit 1) addrE
      env aenv hw3 rfl
      (by simp [valAtE, GExpr.eval, hw3]) rfl hadr
      (by simp [AvoidsVar, GExpr.freeVars]) hcasA2 (by simp [AvoidsVar, GExpr.freeVars])
      hadri hd hcas2
  refine dSafe_seq_of rfl rfl rfl hc1 (dSafe_seq_of rfl rfl rfl hc2
    (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_
      (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_
        (dSafe_seq_of rfl rfl rfl hc2 hc1))))))
  · -- limb 3, the lookup
    exact lookupOn_dSafe dim off (2 * W3) (L + 1) AD PP HP 3
      (GExpr.mul (GExpr.lit 2) w3E) (GExpr.add ellE (GExpr.lit 1)) addrE ppE helpE
      (GExpr.lit 3) tOffE env aenv
      (by simp [GExpr.eval, hw3]) (by simp [GExpr.eval, hell]) hadr hpp hhelp rfl
      hadri hadrS hppi hppS hppj
      (by simpa [AvoidsVar, GExpr.freeVars] using hellS)
      hhelpS hhelpj (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
      hd hW3 hppcap hadcap hdisj (by simpa using hout) (by simpa using hsep)
  · -- limb 4, the keystone's subtract half, at the helper offset
    show dSafe dim (off + helpE.eval env aenv) (modAddSubOn ellE cbE) env aenv
    rw [hhelp]
    exact modAddSubOn_dSafe dim (off + HP) L ellE cbE env aenv hell hellk hd
      (fun i hi => by have := hhelpband i hi; omega)
  · -- limb 5, the X-basis release sweep
    exact mxSweepOn_dSafe dim off (L + 1) HP 3 _ helpE (GExpr.lit 3) env aenv
      (by simp [GExpr.eval, hell]) hhelp rfl
      (by simpa [AvoidsVar, GExpr.freeVars] using hellk) hhelpk
      (by simp [AvoidsVar, GExpr.freeVars]) hd hout
  · -- limb 6, the gated add-back, at the helper offset
    show dSafe dim (off + helpE.eval env aenv) (modAddBackOn ellE modE cbE) env aenv
    rw [hhelp]
    exact modAddBackOn_dSafe dim (off + HP) L ellE modE cbE env aenv hell helli hellk hd
      (fun i hi => by have := hhelpband i hi; omega)

theorem gLoop3StepOn_dFrag (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE : GExpr) :
    dFrag (gLoop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE) = true := by
  rw [gLoop3Step_factors]
  refine dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
    (dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl (lookupOn_dFrag _ _ _ _ _ _ _)
        (dFrag_seq_of rfl rfl rfl ?_
          (dFrag_seq_of rfl rfl rfl (mxSweepOn_dFrag _ _ _)
            (dFrag_seq_of rfl rfl rfl ?_
              (dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
                (cxCascadeOn_dFrag _ _ _ _ _)))))))
  · rw [dFrag_embed_iff]; exact modAddSubOn_dFrag _ _
  · rw [dFrag_embed_iff]; exact modAddBackOn_dFrag _ _ _


/-! ### §10c. ★★★★★ THE CAPSTONE, INSTANTIATED — the hypothesis bundle IS satisfiable

⚠ A theorem with twenty hypotheses and no witness is the shape this repo has been burned by: an
INHABITED-looking bundle whose clauses are jointly unsatisfiable passes `#verify_clean` exactly like
a real one.  §10c discharges every hypothesis of §10b at the SHIPPED layout `Layout.cfg3`, so the
capstone is known non-vacuous.

At `cfg3`: `w3 = 3`, `ell = 4`, `dlog = ⟨0,9,3⟩`, `res = ⟨25,6,3⟩`, `addr = ⟨41,6,1⟩`,
`pp = ⟨47,64,1⟩`, `help = ⟨111,18,1⟩`; `j = 2`, `k = 0`; device `129 = cfg3.help.hi`. -/

theorem gLoop3StepOn_dSafe_at_cfg3 (aenv : ArrEnv) :
    dSafe 129 0
      (gLoop3StepOn (GExpr.lit 3) (GExpr.lit 4) (GExpr.lit 13) (GExpr.lit 0) (GExpr.lit 25)
        (GExpr.lit 41) (GExpr.lit 47) (GExpr.lit 111) (GExpr.lit 2) (GExpr.lit 0)
        (GExpr.lit 0) (GExpr.lit 0)) [] aenv := by
  refine gLoop3StepOn_dSafe 129 0 3 4 41 47 111
    (GExpr.lit 3) (GExpr.lit 4) (GExpr.lit 13) (GExpr.lit 0) (GExpr.lit 25) (GExpr.lit 41)
    (GExpr.lit 47) (GExpr.lit 111) (GExpr.lit 2) (GExpr.lit 0) (GExpr.lit 0) (GExpr.lit 0)
    [] aenv rfl rfl rfl rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by omega) (by omega) (by norm_num) (by omega) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  -- ⚠ every alternative below must CLOSE its goal: `first` commits to the first branch that merely
  -- makes progress, so a non-closing `simp` placed early silently leaves goals behind.
  all_goals first
    | (intro S j hS hj; omega)
    | (intro i hi; refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval]) <;> omega)
    | (intro i hi; omega)
    | (simp [AvoidsVar, GExpr.freeVars, valAtE]; done)
    | (simp [GExpr.eval]; omega)
    | omega

/-- ★★★★★ **`gLoop3Step`'s DENSITY CHANNEL, ∀ LAYOUT** — the whole step gadget, assembled from its
eight limbs, with nothing gadget-specific in the proof. -/
theorem gLoop3StepOn_channel
    (dim off W3 L AD PP HP : Nat)
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hw3 : w3E.eval env aenv = W3) (hell : ellE.eval env aenv = L)
    (hadr : addrE.eval env aenv = AD) (hpp : ppE.eval env aenv = PP)
    (hhelp : helpE.eval env aenv = HP)
    (hw3i : AvoidsVar w3E "i") (hw3S : AvoidsVar w3E "S") (hw3k : AvoidsVar w3E "k")
    (helli : AvoidsVar ellE "b") (hellk : AvoidsVar ellE "k")
    (hellS : AvoidsVar ellE "S")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppj : AvoidsVar ppE "jOut")
    (hhelpS : AvoidsVar helpE "S") (hhelpj : AvoidsVar helpE "jOut")
    (hhelpk : AvoidsVar helpE "k")
    (hd : 0 < dim) (hW3 : 0 < 2 * W3)
    (hppcap : off + PP + 2 ^ (2 * W3) ≤ dim) (hadcap : off + AD + 2 * W3 ≤ dim)
    (hdisj : PP + 2 ^ (2 * W3) ≤ AD ∨ AD + 2 * W3 ≤ PP)
    (hout : ∀ j, j < L + 1 → off + (HP + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ (2 * W3) → j < L + 1 → PP + S ≠ HP + 3 * j)
    (hhelpband : ∀ i, i ≤ L + 1 → off + HP + (3 * i + 2) < dim)
    (hcas1 : ∀ i, i < W3 →
      off + (dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + W3 + 1 * i) < dim
      ∧ dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1) + 3 * i ≠ AD + W3 + 1 * i)
    (hcas2 : ∀ i, i < W3 →
      off + (resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1) + 3 * i ≠ AD + 1 * i)
    (hcasA1 : AvoidsVar (valAtE dlogE (GExpr.mul jE w3E)) "i")
    (hcasA2 : AvoidsVar (valAtE resE (GExpr.mul kE w3E)) "i")
    (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (gLoop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE).toBaseCom
          aenv dim env off = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (dSem aenv off
            (gLoop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE) env f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dim hd _
      (gLoop3StepOn_dFrag w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE cbE) aenv env off
      (gLoop3StepOn_dSafe dim off W3 L AD PP HP w3E ellE modE dlogE resE addrE ppE helpE jE kE
        tOffE cbE env aenv hw3 hell hadr hpp hhelp hw3i hw3S hw3k helli hellk hellS hadri hadrS
        hppi hppS hppj hhelpS hhelpj hhelpk hd hW3 hppcap hadcap hdisj hout hsep hhelpband
        hcas1 hcas2 hcasA1 hcasA2)
  exact ⟨C, hC, hv f⟩


/-! ## §11. ★★★★★ THE VENT COLUMN, ∀ LAYOUT — shared by `gLoop4Step` and `gUnloop3Step`

`ventPhaseup` is the paper's phase correction (main.tex:1465-1487): build both power-product
halves, apply `W` outcome-conditioned masked-flip layers, release both halves.

★ IT EXERCISES THE PHASE-BODIED `cif` ARM.  Each layer is `Circ.cif <outcome slot> maskedPhaseFlips`,
and `maskedPhaseFlips` is a pure `ctrl _ (Circ.Z _)` network.  ⚠ §5's scope note applies with full
force here: on the diagonal BOTH branches of that conditional are the identity, so this column's
theorem says the vent moves no probability mass — NOT that its phase correction is right.  The vent
exists to fix a PHASE, and that is precisely what `pureOf → pureOf` cannot see. -/

def maskedPhaseFlipsOn (kLE kHE plE phE tOffE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "maskedPhaseFlips" [kLE, kHE, plE, phE, tOffE])

theorem maskedPhaseFlipsOn_shape (kLE kHE plE phE tOffE : GExpr) :
    maskedPhaseFlipsOn kLE kHE plE phE tOffE =
      Circ.forRange "mL" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) kLE)
        (Circ.forRange "mH" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) kHE)
          (Circ.ite (GPred.testBit (GExpr.idx "Tbar" (GExpr.add tOffE (GExpr.var "mL")))
              (GExpr.var "mH"))
            (Circ.ctrl (GExpr.add plE (GExpr.var "mL"))
              (Circ.Z (GExpr.add phE (GExpr.var "mH")))) Circ.skip)) := rfl

/-- ★★★★★ **THE MASKED PHASE-FLIP NETWORK'S WIRE CONDITIONS, ∀ LAYOUT.**

⚠ `hsep` is what makes each flip a genuine TWO-wire controlled phase: at `PL + mL = PH + mH` the
emitted gate would be `controlled_Rz w w`, which is not a controlled phase at all. -/
theorem maskedPhaseFlipsOn_dSafe (dim off KL KH PL PH : Nat) (kLE kHE plE phE tOffE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hkL : kLE.eval env aenv = KL) (hkH : kHE.eval env aenv = KH)
    (hpl : plE.eval env aenv = PL) (hph : phE.eval env aenv = PH)
    (hkHL : AvoidsVar kHE "mL")
    (hplL : AvoidsVar plE "mL") (hplH : AvoidsVar plE "mH")
    (hphL : AvoidsVar phE "mL") (hphH : AvoidsVar phE "mH")
    (hd : 0 < dim)
    (hband : ∀ mL mH, mL < 2 ^ KL → mH < 2 ^ KH →
      off + (PL + mL) < dim ∧ off + (PH + mH) < dim ∧ PL + mL ≠ PH + mH) :
    dSafe dim off (maskedPhaseFlipsOn kLE kHE plE phE tOffE) env aenv := by
  rw [maskedPhaseFlipsOn_shape]
  have hPL2 : ∀ u v : Nat, plE.eval (("mH", v) :: ("mL", u) :: env) aenv = PL := by
    intro u v; rw [eval_cons2_of_avoids plE hplL hplH env aenv v u, hpl]
  have hPH2 : ∀ u v : Nat, phE.eval (("mH", v) :: ("mL", u) :: env) aenv = PH := by
    intro u v; rw [eval_cons2_of_avoids phE hphL hphH env aenv v u, hph]
  have hKH1 : ∀ u : Nat, kHE.eval (("mL", u) :: env) aenv = KH := by
    intro u; rw [eval_cons_of_avoids kHE hkHL env aenv u, hkH]
  refine dSafe_forRange_of hd (fun mL hmL => ?_)
  have hmLb : mL < 2 ^ KL := by
    have h0 : mL < GExpr.eval env aenv (GExpr.pow (GExpr.lit 2) kLE)
        - GExpr.eval env aenv (GExpr.lit 0) := hmL
    simp only [GExpr.eval, hkL] at h0
    omega
  refine dSafe_forRange_of hd (fun mH hmH => ?_)
  have hmHb : mH < 2 ^ KH := by
    have h0 : mH < GExpr.eval (("mL", GExpr.eval env aenv (GExpr.lit 0) + mL) :: env) aenv
        (GExpr.pow (GExpr.lit 2) kHE)
        - GExpr.eval (("mL", GExpr.eval env aenv (GExpr.lit 0) + mL) :: env) aenv
            (GExpr.lit 0) := hmH
    simp only [GExpr.eval, hKH1] at h0
    omega
  obtain ⟨hb1, hb2, hb3⟩ := hband _ _ hmLb hmHb
  refine dSafe_ite_of ?_ hd
  refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hPL2, hPH2]) <;> omega

theorem maskedPhaseFlipsOn_dFrag (kLE kHE plE phE tOffE : GExpr) :
    dFrag (maskedPhaseFlipsOn kLE kHE plE phE tOffE) = true := by
  rw [maskedPhaseFlipsOn_shape, dFrag_forRange_iff, dFrag_forRange_iff]
  exact dFrag_ite_of _ (dFrag_CZ _ _) dFrag_skip

/-! ### §11b. `ventPhaseup` -/

def ventOn (nE WE addrE plE phE tOffE mbE msE : GExpr) : Circ :=
  Circ.expand envD 2
    (Circ.call "ventPhaseup" [nE, WE, addrE, plE, phE, tOffE, mbE, msE])

theorem ventOn_shape (nE WE addrE plE phE tOffE mbE msE : GExpr) :
    ventOn nE WE addrE plE phE tOffE mbE msE =
      Circ.seq (ppBuildOn (GExpr.div nE (GExpr.lit 2)) addrE plE)
        (Circ.seq
          (ppBuildOn (GExpr.sub nE (GExpr.div nE (GExpr.lit 2)))
            (GExpr.add addrE (GExpr.div nE (GExpr.lit 2))) phE)
          (Circ.seq
            (Circ.forRange "b" (GExpr.lit 0) WE
              (Circ.cif (GExpr.add mbE (GExpr.mul msE (GExpr.var "b")))
                (maskedPhaseFlipsOn (GExpr.div nE (GExpr.lit 2))
                  (GExpr.sub nE (GExpr.div nE (GExpr.lit 2))) plE phE
                  (GExpr.add tOffE (GExpr.mul (GExpr.var "b")
                    (GExpr.pow (GExpr.lit 2) (GExpr.div nE (GExpr.lit 2))))))))
            (Circ.seq (ppReleaseOn (GExpr.div nE (GExpr.lit 2)) addrE plE)
              (ppReleaseOn (GExpr.sub nE (GExpr.div nE (GExpr.lit 2)))
                (GExpr.add addrE (GExpr.div nE (GExpr.lit 2))) phE)))) := rfl

theorem ventOn_dFrag (nE WE addrE plE phE tOffE mbE msE : GExpr) :
    dFrag (ventOn nE WE addrE plE phE tOffE mbE msE) = true := by
  rw [ventOn_shape]
  refine dFrag_seq_of rfl rfl rfl (ppBuildOn_dFrag _ _ _)
    (dFrag_seq_of rfl rfl rfl (ppBuildOn_dFrag _ _ _)
      (dFrag_seq_of rfl rfl rfl ?_
        (dFrag_seq_of rfl rfl rfl (ppReleaseOn_dFrag _ _ _) (ppReleaseOn_dFrag _ _ _))))
  rw [dFrag_forRange_iff, dFrag_cif_iff]
  exact maskedPhaseFlipsOn_dFrag _ _ _ _ _


/-- ★★★★★ **THE VENT COLUMN'S WIRE CONDITIONS, ∀ LAYOUT.**

Five limbs: two power-product builds, `W` outcome-conditioned phase layers, two releases.  The
hypothesis list is the union of theirs, plus one bound on the OUTCOME-SLOT wire the conditionals
guard on.

⚠ `hguard` bounds that guard wire and nothing more.  Per §5 and `DensityStepChannels` §7, on this
rail a `Circ.cif` branches on a QUANTUM wire, so this says the layer is well-formed — not that it
reads the outcome it was written to read. -/
theorem ventOn_dSafe (dim off N W AD PL PH MB MS : Nat)
    (nE WE addrE plE phE tOffE mbE msE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hn : nE.eval env aenv = N) (hW : WE.eval env aenv = W) (hadr : addrE.eval env aenv = AD)
    (hpl : plE.eval env aenv = PL) (hph : phE.eval env aenv = PH)
    (hmb : mbE.eval env aenv = MB) (hms : msE.eval env aenv = MS)
    (hnb : AvoidsVar nE "b") (hni : AvoidsVar nE "i") (hnS : AvoidsVar nE "S")
    (hnmL : AvoidsVar nE "mL")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hpli : AvoidsVar plE "i") (hplS : AvoidsVar plE "S")
    (hplb : AvoidsVar plE "b") (hplL : AvoidsVar plE "mL") (hplH : AvoidsVar plE "mH")
    (hphi : AvoidsVar phE "i") (hphS : AvoidsVar phE "S")
    (hphb : AvoidsVar phE "b") (hphL : AvoidsVar phE "mL") (hphH : AvoidsVar phE "mH")
    (hmbb : AvoidsVar mbE "b") (hmsb : AvoidsVar msE "b")
    (hd : 0 < dim) (hNlo : 0 < N / 2) (hNhi : 0 < N - N / 2)
    (hplcap : off + PL + 2 ^ (N / 2) ≤ dim) (hphcap : off + PH + 2 ^ (N - N / 2) ≤ dim)
    (hadrlo : off + AD + N / 2 ≤ dim) (hadrhi : off + (AD + N / 2) + (N - N / 2) ≤ dim)
    (hdlo : PL + 2 ^ (N / 2) ≤ AD ∨ AD + N / 2 ≤ PL)
    (hdhi : PH + 2 ^ (N - N / 2) ≤ AD + N / 2 ∨ (AD + N / 2) + (N - N / 2) ≤ PH)
    (hguard : ∀ b, b < W → off + (MB + MS * b) < dim)
    (hflip : ∀ mL mH, mL < 2 ^ (N / 2) → mH < 2 ^ (N - N / 2) →
      off + (PL + mL) < dim ∧ off + (PH + mH) < dim ∧ PL + mL ≠ PH + mH) :
    dSafe dim off (ventOn nE WE addrE plE phE tOffE mbE msE) env aenv := by
  rw [ventOn_shape]
  have hlo : (GExpr.div nE (GExpr.lit 2)).eval env aenv = N / 2 := by simp [GExpr.eval, hn]
  have hhi : (GExpr.sub nE (GExpr.div nE (GExpr.lit 2))).eval env aenv = N - N / 2 := by
    simp [GExpr.eval, hn]
  have hadr2 : (GExpr.add addrE (GExpr.div nE (GExpr.lit 2))).eval env aenv = AD + N / 2 := by
    simp [GExpr.eval, hn, hadr]
  have hAvLo : AvoidsVar (GExpr.div nE (GExpr.lit 2)) "i" := by
    simpa [AvoidsVar, GExpr.freeVars] using hni
  have hAvLoS : AvoidsVar (GExpr.div nE (GExpr.lit 2)) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using hnS
  have hAvHi : AvoidsVar (GExpr.sub nE (GExpr.div nE (GExpr.lit 2))) "i" := by
    simpa [AvoidsVar, GExpr.freeVars] using hni
  have hAvHiS : AvoidsVar (GExpr.sub nE (GExpr.div nE (GExpr.lit 2))) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using hnS
  have hAvA2 : AvoidsVar (GExpr.add addrE (GExpr.div nE (GExpr.lit 2))) "i" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hadri, hni⟩
  have hAvA2S : AvoidsVar (GExpr.add addrE (GExpr.div nE (GExpr.lit 2))) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hadrS, hnS⟩
  have hbuildLo := ppBuildOn_dSafe dim off (N / 2) AD PL _ addrE plE env aenv hlo hadr hpl
    hadri hadrS hpli hplS hd hNlo hplcap hadrlo hdlo
  have hbuildHi := ppBuildOn_dSafe dim off (N - N / 2) (AD + N / 2) PH _ _ phE env aenv
    hhi hadr2 hph hAvA2 hAvA2S hphi hphS hd hNhi hphcap hadrhi hdhi
  have hrelLo := ppReleaseOn_dSafe dim off (N / 2) AD PL _ addrE plE env aenv hlo hadr hpl
    hadri hadrS hpli hplS hd hplcap hadrlo hdlo
  have hrelHi := ppReleaseOn_dSafe dim off (N - N / 2) (AD + N / 2) PH _ _ phE env aenv
    hhi hadr2 hph hAvA2 hAvA2S hphi hphS hd hphcap hadrhi hdhi
  refine dSafe_seq_of rfl rfl rfl hbuildLo (dSafe_seq_of rfl rfl rfl hbuildHi
    (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl hrelLo hrelHi)))
  -- the `W` outcome-conditioned phase layers
  refine dSafe_forRange_of hd (fun b hb => ?_)
  have hbW : b < W := by
    have h0 : b < GExpr.eval env aenv WE - GExpr.eval env aenv (GExpr.lit 0) := hb
    simp only [GExpr.eval, hW] at h0
    omega
  refine ⟨?_, ?_⟩
  · have hg := hguard b hbW
    have e1 : ∀ v : Nat, mbE.eval (("b", v) :: env) aenv = MB := by
      intro v; rw [eval_cons_of_avoids mbE hmbb env aenv v, hmb]
    have e2 : ∀ v : Nat, msE.eval (("b", v) :: env) aenv = MS := by
      intro v; rw [eval_cons_of_avoids msE hmsb env aenv v, hms]
    simp [GExpr.eval, e1, e2]
    omega
  · refine maskedPhaseFlipsOn_dSafe dim off (N / 2) (N - N / 2) PL PH _ _ plE phE _ _ aenv
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd (fun mL mH h1 h2 => hflip mL mH h1 h2)
    · rw [eval_cons_of_avoids _ (by simpa [AvoidsVar, GExpr.freeVars] using hnb) env aenv _]
      exact hlo
    · rw [eval_cons_of_avoids _ (by simpa [AvoidsVar, GExpr.freeVars] using hnb) env aenv _]
      exact hhi
    · rw [eval_cons_of_avoids plE hplb env aenv _]; exact hpl
    · rw [eval_cons_of_avoids phE hphb env aenv _]; exact hph
    · simpa [AvoidsVar, GExpr.freeVars] using hnmL
    · exact hplL
    · exact hplH
    · exact hphL
    · exact hphH


/-! ## §12. ★★★★★ THE COMPARISON COLUMN, ∀ LAYOUT — `gLoop4Step` / `gUnloop3Step`'s extra limb

`gidneyCompare` is the paper's conditional comparison (main.tex:1298, py `qpu.z(Q_a < b)`):
a full forward carry sweep, a copy of the top carry to the flag, a measured reverse sweep, then the
PHASE FLIP and the flag's release.

⚠ `gidneyLast` carries the SAME `i = 0` alias as `gidneyInterior` (§9): its second gate is
`CX (3(i−1)+2) (3i+2)`, which at `i = 0` is `CX 2 2` under truncated subtraction.  Here the guard is
not an `ite` — `gidneyForward` calls it at index `n − 1`, so the precondition surfaces as `2 ≤ N`. -/

def gidneyLastOn (iE : GExpr) : Circ := Circ.expand envD 1 (Circ.call "gidneyLast" [iE])

theorem gidneyLastOn_shape (iE : GExpr) :
    gidneyLastOn iE =
      Circ.seq
        (Circ.CCX (GExpr.mul (GExpr.lit 3) iE)
          (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 1))
          (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2)))
        (Circ.CX (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.sub iE (GExpr.lit 1))) (GExpr.lit 2))
          (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2))) := rfl

theorem gidneyLastOn_dSafe (dim off I : Nat) (iE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hiv : iE.eval env aenv = I) (hi0 : 0 < I) (hb : off + (3 * I + 2) < dim) :
    dSafe dim off (gidneyLastOn iE) env aenv := by
  rw [gidneyLastOn_shape]
  refine dSafe_seq_of rfl rfl rfl ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega

theorem gidneyLastOn_dFrag (iE : GExpr) : dFrag (gidneyLastOn iE) = true := by
  rw [gidneyLastOn_shape]
  exact dFrag_seq_of rfl rfl rfl (dFrag_CCX _ _ _) (dFrag_CX _ _)

def gidneyMeasLastRevOn (iE cbE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "gidneyMeasLastRev" [iE, cbE])

theorem gidneyMeasLastRevOn_shape (iE cbE : GExpr) :
    gidneyMeasLastRevOn iE cbE =
      Circ.seq
        (Circ.CX (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.sub iE (GExpr.lit 1))) (GExpr.lit 2))
          (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2)))
        (Circ.mz (GExpr.add (GExpr.mul (GExpr.lit 3) iE) (GExpr.lit 2))) := rfl

theorem gidneyMeasLastRevOn_dSafe (dim off I : Nat) (iE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hiv : iE.eval env aenv = I) (hi0 : 0 < I) (hb : off + (3 * I + 2) < dim) :
    dSafe dim off (gidneyMeasLastRevOn iE cbE) env aenv := by
  rw [gidneyMeasLastRevOn_shape]
  refine dSafe_seq_of rfl rfl rfl ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine dSafe_mz dim off _ _ _ ?_
    (try simp [GExpr.eval, hiv]); omega

theorem gidneyMeasLastRevOn_dFrag (iE cbE : GExpr) :
    dFrag (gidneyMeasLastRevOn iE cbE) = true := by
  rw [gidneyMeasLastRevOn_shape]
  exact dFrag_seq_of rfl rfl rfl (dFrag_CX _ _) (dFrag_mz _)

/-! ### §12b. The two sweeps -/

def gidneyForwardOn (nE : GExpr) : Circ := Circ.expand envD 3 (Circ.call "gidneyForward" [nE])

theorem gidneyForwardOn_shape (nE : GExpr) :
    gidneyForwardOn nE =
      Circ.seq (fwdPropOn (GExpr.sub nE (GExpr.lit 1)))
        (gidneyLastOn (GExpr.sub nE (GExpr.lit 1))) := rfl

/-- ⚠ `2 ≤ N` is FORCED by `gidneyLast`'s alias at index `N − 1`. -/
theorem gidneyForwardOn_dSafe (dim off N : Nat) (nE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hd : 0 < dim) (hN : 2 ≤ N)
    (hband : ∀ i, i ≤ N → off + (3 * i + 2) < dim) :
    dSafe dim off (gidneyForwardOn nE) env aenv := by
  rw [gidneyForwardOn_shape]
  refine dSafe_seq_of rfl rfl rfl ?_ ?_
  · refine fwdPropOn_dSafe dim off (N - 1) _ env aenv (by simp [GExpr.eval, hnv]) hd
      (fun i hi => ?_) ?_
    · have := hband (i + 1) (by omega); omega
    · have := hband 1 (by omega); omega
  · exact gidneyLastOn_dSafe dim off (N - 1) _ env aenv (by simp [GExpr.eval, hnv]) (by omega)
      (by have := hband (N - 1) (by omega); omega)

theorem gidneyForwardOn_dFrag (nE : GExpr) : dFrag (gidneyForwardOn nE) = true := by
  rw [gidneyForwardOn_shape]
  exact dFrag_seq_of rfl rfl rfl (fwdPropOn_dFrag _) (gidneyLastOn_dFrag _)

def gidneyMeasReverseOn (nE cbE : GExpr) : Circ :=
  Circ.expand envD 2 (Circ.call "gidneyMeasReverse" [nE, cbE])

theorem gidneyMeasReverseOn_shape (nE cbE : GExpr) :
    gidneyMeasReverseOn nE cbE =
      Circ.seq (gidneyMeasLastRevOn (GExpr.sub nE (GExpr.lit 1)) cbE)
        (Circ.seq
          (Circ.forRange "k" (GExpr.lit 0) (GExpr.sub nE (GExpr.lit 2))
            (gidneyMeasInteriorRevOn
              (GExpr.sub (GExpr.sub nE (GExpr.lit 2)) (GExpr.var "k")) cbE))
          (gidneyMeasFirstRevOn cbE)) := rfl

theorem gidneyMeasReverseOn_dSafe (dim off N : Nat) (nE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hnk : AvoidsVar nE "k")
    (hd : 0 < dim) (hN : 2 ≤ N)
    (hband : ∀ i, i ≤ N → off + (3 * i + 2) < dim) :
    dSafe dim off (gidneyMeasReverseOn nE cbE) env aenv := by
  rw [gidneyMeasReverseOn_shape]
  have hfirst : off + 4 < dim := by have := hband 1 (by omega); omega
  have hNk : ∀ v : Nat, nE.eval (("k", v) :: env) aenv = N := by
    intro v; rw [eval_cons_of_avoids nE hnk env aenv v, hnv]
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_)
  · exact gidneyMeasLastRevOn_dSafe dim off (N - 1) _ cbE env aenv
      (by simp [GExpr.eval, hnv]) (by omega) (by have := hband (N - 1) (by omega); omega)
  · refine dSafe_forRange_of hd (fun k hk => ?_)
    have hkb : k < N - 2 := by
      have h0 : k < GExpr.eval env aenv (GExpr.sub nE (GExpr.lit 2))
          - GExpr.eval env aenv (GExpr.lit 0) := hk
      simp only [GExpr.eval, hnv] at h0
      omega
    have hidx : GExpr.eval (("k", GExpr.eval env aenv (GExpr.lit 0) + k) :: env) aenv
        (GExpr.sub (GExpr.sub nE (GExpr.lit 2)) (GExpr.var "k")) = N - 2 - k := by
      simp [GExpr.eval, hNk]
    refine gidneyMeasInteriorRevOn_dSafe dim off (N - 2 - k) _ cbE _ aenv hidx (by omega) ?_
    have := hband (N - 2 - k + 1) (by omega)
    omega
  · exact gidneyMeasFirstRevOn_dSafe dim off cbE _ aenv hfirst

theorem gidneyMeasReverseOn_dFrag (nE cbE : GExpr) :
    dFrag (gidneyMeasReverseOn nE cbE) = true := by
  rw [gidneyMeasReverseOn_shape]
  refine dFrag_seq_of rfl rfl rfl (gidneyMeasLastRevOn_dFrag _ _)
    (dFrag_seq_of rfl rfl rfl ?_ (gidneyMeasFirstRevOn_dFrag _))
  rw [dFrag_forRange_iff]
  exact gidneyMeasInteriorRevOn_dFrag _ _

/-! ### §12c. The comparison itself -/

def gidneyCompareRawOn (nE cbE : GExpr) : Circ :=
  Circ.expand envD 4 (Circ.call "gidneyCompareRaw" [nE, cbE])

theorem gidneyCompareRawOn_shape (nE cbE : GExpr) :
    gidneyCompareRawOn nE cbE =
      Circ.seq (gidneyForwardOn nE)
        (Circ.seq
          (Circ.CX
            (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.sub nE (GExpr.lit 1))) (GExpr.lit 2))
            (GExpr.add (GExpr.mul (GExpr.lit 3) nE) (GExpr.lit 2)))
          (gidneyMeasReverseOn nE cbE)) := rfl

theorem gidneyCompareRawOn_dSafe (dim off N : Nat) (nE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hnk : AvoidsVar nE "k")
    (hd : 0 < dim) (hN : 2 ≤ N)
    (hband : ∀ i, i ≤ N → off + (3 * i + 2) < dim) :
    dSafe dim off (gidneyCompareRawOn nE cbE) env aenv := by
  rw [gidneyCompareRawOn_shape]
  refine dSafe_seq_of rfl rfl rfl
    (gidneyForwardOn_dSafe dim off N nE env aenv hnv hd hN hband)
    (dSafe_seq_of rfl rfl rfl ?_
      (gidneyMeasReverseOn_dSafe dim off N nE cbE env aenv hnv hnk hd hN hband))
  have h1 := hband (N - 1) (by omega)
  have h2 := hband N (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hnv]) <;> omega

theorem gidneyCompareRawOn_dFrag (nE cbE : GExpr) :
    dFrag (gidneyCompareRawOn nE cbE) = true := by
  rw [gidneyCompareRawOn_shape]
  exact dFrag_seq_of rfl rfl rfl (gidneyForwardOn_dFrag _)
    (dFrag_seq_of rfl rfl rfl (dFrag_CX _ _) (gidneyMeasReverseOn_dFrag _ _))

/-- `gidneyCompare` — raw comparison, then the PHASE FLIP py's `qpu.z` demands, then the flag's
release.  ⚠ The `Z ⨾ mz` tail is NOT an `isMx` cell (`Z` is `Rz _ 0`, not `H`), so it goes through
the structural `.seq` arm — the recognisers correctly decline it. -/
def gidneyCompareOn (nE cbE : GExpr) : Circ :=
  Circ.expand envD 5 (Circ.call "gidneyCompare" [nE, cbE])

theorem gidneyCompareOn_shape (nE cbE : GExpr) :
    gidneyCompareOn nE cbE =
      Circ.seq (gidneyCompareRawOn nE cbE)
        (Circ.seq (Circ.Z (GExpr.add (GExpr.mul (GExpr.lit 3) nE) (GExpr.lit 2)))
          (Circ.mz (GExpr.add (GExpr.mul (GExpr.lit 3) nE) (GExpr.lit 2)))) := rfl

/-- ★★★★★ **THE COMPARISON'S WIRE CONDITIONS, ∀ LAYOUT.** -/
theorem gidneyCompareOn_dSafe (dim off N : Nat) (nE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hnk : AvoidsVar nE "k")
    (hd : 0 < dim) (hN : 2 ≤ N)
    (hband : ∀ i, i ≤ N → off + (3 * i + 2) < dim) :
    dSafe dim off (gidneyCompareOn nE cbE) env aenv := by
  rw [gidneyCompareOn_shape]
  have hN2 := hband N (by omega)
  refine dSafe_seq_of rfl rfl rfl
    (gidneyCompareRawOn_dSafe dim off N nE cbE env aenv hnv hnk hd hN hband)
    (dSafe_seq_of rfl rfl rfl ?_ ?_)
  · show off + (GExpr.add (GExpr.mul (GExpr.lit 3) nE) (GExpr.lit 2)).eval env aenv < dim
    simp [GExpr.eval, hnv]
    omega
  · refine dSafe_mz dim off _ _ _ ?_
    simp [GExpr.eval, hnv]
    omega

theorem gidneyCompareOn_dFrag (nE cbE : GExpr) : dFrag (gidneyCompareOn nE cbE) = true := by
  rw [gidneyCompareOn_shape]
  exact dFrag_seq_of rfl rfl rfl (gidneyCompareRawOn_dFrag _ _)
    (dFrag_seq_of rfl rfl rfl (dFrag_Rz _ _) (dFrag_mz _))


/-! ## §13. ★★★★★ `gLoop4Step` AND `gUnloop3Step` — the last two step gadgets

Both have the shape `gLoop3Step` has, plus TWO extra limbs: a compute-bodied `Circ.cif` carrying
the conditional comparison, and the vent.  Neither needs a new construct: §7c's carrier admits the
conditional and `dSafe_cif_iff` / `dFrag_cif_iff` handle it, §12 supplies the comparison and §11 the
vent.

⚠ READ `DensityStepChannels` §7 BEFORE QUOTING ANYTHING HERE.  The `cif` guards on an ABSOLUTE slot
index while the flag it means to read was measured inside `embed accBase`; on this rail those are
different wires and `deferred_guard_ignores_the_outcome` proves the guard cannot see the outcome.
The theorems below are sound statements about the LOWERED circuit and must NOT be read as
validating the paper's conditional lookup/comparison. -/

def gLoop4StepOn (w4E fE truncE resE accE addrE ppE jE tOffE cbE : GExpr) : Circ :=
  Circ.expand envD 6
    (Circ.call "gLoop4Step" [w4E, fE, truncE, resE, accE, addrE, ppE, jE, tOffE, cbE])

/-- ★★★★★ **THE FACTORS EQUATION for `gLoop4Step`** — by `rfl`, so this is the frozen AST. -/
theorem gLoop4Step_factors (w4E fE truncE resE accE addrE ppE jE tOffE cbE : GExpr) :
    gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE =
      Circ.seq
        (cxCascadeOn w4E (GExpr.lit 3) (valAtE resE (GExpr.mul jE w4E)) (GExpr.lit 1) addrE)
        (Circ.seq
          (Circ.expand envD 2
            (Circ.call "lookupPP"
              [w4E, GExpr.add fE (GExpr.lit 1), addrE, ppE, accE, GExpr.lit 3, tOffE]))
          (Circ.seq
            (Circ.embed accE (modAddSubOn fE cbE))
            (Circ.seq
              (mxSweepOn (GExpr.add fE (GExpr.lit 1)) accE (GExpr.lit 3))
              (Circ.seq
                (Circ.embed accE (modAddBackOn fE truncE cbE))
                (Circ.seq
                  (Circ.cif
                    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add fE (GExpr.lit 1)))
                      (GExpr.lit 2))
                    (Circ.seq
                      (Circ.expand envD 2
                        (Circ.call "lookupPP"
                          [w4E, GExpr.add fE (GExpr.lit 1), addrE, ppE, accE, GExpr.lit 3,
                           GExpr.add tOffE (GExpr.pow (GExpr.lit 2) w4E)]))
                      (Circ.seq
                        (Circ.embed accE (gidneyCompareOn (GExpr.add fE (GExpr.lit 1)) cbE))
                        (mxSweepOn (GExpr.add fE (GExpr.lit 1)) accE (GExpr.lit 3)))))
                  (Circ.seq
                    (ventOn w4E (GExpr.add fE (GExpr.lit 1)) addrE ppE
                      (GExpr.add ppE (GExpr.pow (GExpr.lit 2)
                        (GExpr.div w4E (GExpr.lit 2))))
                      (GExpr.mul tOffE (GExpr.lit 4096)) accE (GExpr.lit 3))
                    (cxCascadeOn w4E (GExpr.lit 3) (valAtE resE (GExpr.mul jE w4E))
                      (GExpr.lit 1) addrE))))))) := rfl

def gUnloop3StepOn
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE : GExpr) : Circ :=
  Circ.expand envD 6
    (Circ.call "gUnloop3Step"
      [w3E, ellE, modE, dlogE, resE, addrE, ppE, helpE, jE, kE, tOffE, ventE, cbE])

/-- ★★★★★ **THE FACTORS EQUATION for `gUnloop3Step`** — by `rfl`. -/
theorem gUnloop3Step_factors
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE : GExpr) :
    gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE =
      Circ.seq
        (cxCascadeOn w3E (GExpr.lit 3) (valAtE dlogE (GExpr.mul jE w3E)) (GExpr.lit 1)
          (GExpr.add addrE w3E))
        (Circ.seq
          (cxCascadeOn w3E (GExpr.lit 3) (valAtE resE (GExpr.mul kE w3E)) (GExpr.lit 1) addrE)
          (Circ.seq
            (Circ.expand envD 2
              (Circ.call "lookupPP"
                [GExpr.mul (GExpr.lit 2) w3E, GExpr.add ellE (GExpr.lit 1), addrE, ppE, helpE,
                 GExpr.lit 3, tOffE]))
            (Circ.seq
              (Circ.embed helpE (modAddSubOn ellE cbE))
              (Circ.seq
                (mxSweepOn (GExpr.add ellE (GExpr.lit 1)) helpE (GExpr.lit 3))
                (Circ.seq
                  (Circ.embed helpE (modAddBackOn ellE modE cbE))
                  (Circ.seq
                    (Circ.cif
                      (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add ellE (GExpr.lit 1)))
                        (GExpr.lit 2))
                      (Circ.seq
                        (Circ.expand envD 2
                          (Circ.call "lookupPP"
                            [GExpr.mul (GExpr.lit 2) w3E, GExpr.add ellE (GExpr.lit 1), addrE,
                             ppE, helpE, GExpr.lit 3,
                             GExpr.add tOffE (GExpr.pow (GExpr.lit 2)
                               (GExpr.mul (GExpr.lit 2) w3E))]))
                        (Circ.seq
                          (Circ.embed helpE
                            (gidneyCompareOn (GExpr.add ellE (GExpr.lit 1)) cbE))
                          (mxSweepOn (GExpr.add ellE (GExpr.lit 1)) helpE (GExpr.lit 3)))))
                    (Circ.seq
                      (ventOn (GExpr.mul (GExpr.lit 2) w3E) (GExpr.add ellE (GExpr.lit 1))
                        addrE ppE
                        (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E))
                        (GExpr.mul ventE (GExpr.lit 4096)) helpE (GExpr.lit 3))
                      (Circ.seq
                        (cxCascadeOn w3E (GExpr.lit 3) (valAtE resE (GExpr.mul kE w3E))
                          (GExpr.lit 1) addrE)
                        (cxCascadeOn w3E (GExpr.lit 3) (valAtE dlogE (GExpr.mul jE w3E))
                          (GExpr.lit 1) (GExpr.add addrE w3E)))))))))) := rfl


/-! ### §13b. ★★★★★ BOTH GADGETS ARE IN THE FRAGMENT, ∀ ARGUMENTS

⚠ `dFrag` is not `rfl`-decidable at symbolic arguments (`isMxRz` decides a `Circ` equality), so these
are ASSEMBLED from `CircMzFragment` §7f — one rule per constructor — exactly as `lookupOn_dFrag` was.
★ The compute-bodied `cif` limb goes through `dFrag_cif_iff`: since §7c the fragment accepts it. -/

theorem gLoop4StepOn_dFrag (w4E fE truncE resE accE addrE ppE jE tOffE cbE : GExpr) :
    dFrag (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE) = true := by
  rw [gLoop4Step_factors]
  refine dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
    (dFrag_seq_of rfl rfl rfl (lookupOn_dFrag _ _ _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl ?_
        (dFrag_seq_of rfl rfl rfl (mxSweepOn_dFrag _ _ _)
          (dFrag_seq_of rfl rfl rfl ?_
            (dFrag_seq_of rfl rfl rfl ?_
              (dFrag_seq_of rfl rfl rfl (ventOn_dFrag _ _ _ _ _ _ _ _)
                (cxCascadeOn_dFrag _ _ _ _ _)))))))
  · rw [dFrag_embed_iff]; exact modAddSubOn_dFrag _ _
  · rw [dFrag_embed_iff]; exact modAddBackOn_dFrag _ _ _
  · rw [dFrag_cif_iff]
    refine dFrag_seq_of rfl rfl rfl (lookupOn_dFrag _ _ _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl ?_ (mxSweepOn_dFrag _ _ _))
    rw [dFrag_embed_iff]; exact gidneyCompareOn_dFrag _ _

theorem gUnloop3StepOn_dFrag
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE : GExpr) :
    dFrag (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE)
      = true := by
  rw [gUnloop3Step_factors]
  refine dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
    (dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl (lookupOn_dFrag _ _ _ _ _ _ _)
        (dFrag_seq_of rfl rfl rfl ?_
          (dFrag_seq_of rfl rfl rfl (mxSweepOn_dFrag _ _ _)
            (dFrag_seq_of rfl rfl rfl ?_
              (dFrag_seq_of rfl rfl rfl ?_
                (dFrag_seq_of rfl rfl rfl (ventOn_dFrag _ _ _ _ _ _ _ _)
                  (dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
                    (cxCascadeOn_dFrag _ _ _ _ _)))))))))
  · rw [dFrag_embed_iff]; exact modAddSubOn_dFrag _ _
  · rw [dFrag_embed_iff]; exact modAddBackOn_dFrag _ _ _
  · rw [dFrag_cif_iff]
    refine dFrag_seq_of rfl rfl rfl (lookupOn_dFrag _ _ _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl ?_ (mxSweepOn_dFrag _ _ _))
    rw [dFrag_embed_iff]; exact gidneyCompareOn_dFrag _ _


/-! ### §13c. ★★★★★ `gLoop4Step`'s WIRE CONDITIONS, ∀ LAYOUT

Eight limbs.  The hypothesis list is the union of theirs — every band the gadget touches, every
`AvoidsVar` obligation for an argument that crosses a callee's binder, and one bound on the `cif`
guard wire.  Nothing is bundled away. -/

theorem gLoop4StepOn_dSafe
    (dim off W4 F AD PP AC : Nat)
    (w4E fE truncE resE accE addrE ppE jE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hw4 : w4E.eval env aenv = W4) (hf : fE.eval env aenv = F)
    (hadr : addrE.eval env aenv = AD) (hpp : ppE.eval env aenv = PP)
    (hacc : accE.eval env aenv = AC)
    -- non-capture
    (hw4b : AvoidsVar w4E "b") (hw4i : AvoidsVar w4E "i") (hw4S : AvoidsVar w4E "S")
    (hw4mL : AvoidsVar w4E "mL") (hw4mH : AvoidsVar w4E "mH")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppj : AvoidsVar ppE "jOut")
    (hppb : AvoidsVar ppE "b") (hppmL : AvoidsVar ppE "mL") (hppmH : AvoidsVar ppE "mH")
    (hfS : AvoidsVar fE "S") (hfk : AvoidsVar fE "k") (hfb : AvoidsVar fE "b")
    (haccS : AvoidsVar accE "S") (haccj : AvoidsVar accE "jOut") (hacck : AvoidsVar accE "k")
    (haccb : AvoidsVar accE "b")
    (hcasA : AvoidsVar (valAtE resE (GExpr.mul jE w4E)) "i")
    -- bands
    (hd : 0 < dim) (hW4 : 0 < W4) (hF : 1 ≤ F)
    (hppcap : off + PP + 2 ^ W4 ≤ dim) (hadcap : off + AD + W4 ≤ dim)
    (hdisj : PP + 2 ^ W4 ≤ AD ∨ AD + W4 ≤ PP)
    (hout : ∀ j, j < F + 1 → off + (AC + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ W4 → j < F + 1 → PP + S ≠ AC + 3 * j)
    (haccband : ∀ i, i ≤ F + 1 → off + AC + (3 * i + 2) < dim)
    (hcifg : off + (3 * (F + 1) + 2) < dim)
    (hcas : ∀ i, i < W4 →
      off + (resE.eval env aenv + (3 * (jE.eval env aenv * W4) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ resE.eval env aenv + (3 * (jE.eval env aenv * W4) + 1) + 3 * i ≠ AD + 1 * i)
    -- the vent's own bands
    (hNlo : 0 < W4 / 2) (hNhi : 0 < W4 - W4 / 2)
    (hvplcap : off + PP + 2 ^ (W4 / 2) ≤ dim)
    (hvphcap : off + (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ dim)
    (hvadrlo : off + AD + W4 / 2 ≤ dim)
    (hvadrhi : off + (AD + W4 / 2) + (W4 - W4 / 2) ≤ dim)
    (hvdlo : PP + 2 ^ (W4 / 2) ≤ AD ∨ AD + W4 / 2 ≤ PP)
    (hvdhi : (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ AD + W4 / 2
      ∨ (AD + W4 / 2) + (W4 - W4 / 2) ≤ PP + 2 ^ (W4 / 2))
    (hvflip : ∀ mL mH, mL < 2 ^ (W4 / 2) → mH < 2 ^ (W4 - W4 / 2) →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ (W4 / 2)) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ (W4 / 2)) + mH) :
    dSafe dim off (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE) env aenv := by
  rw [gLoop4Step_factors]
  -- derived non-capture facts for the composite argument expressions
  have hF1S : AvoidsVar (GExpr.add fE (GExpr.lit 1)) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using hfS
  have hF1k : AvoidsVar (GExpr.add fE (GExpr.lit 1)) "k" := by
    simpa [AvoidsVar, GExpr.freeVars] using hfk
  have hphi : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) (GExpr.div w4E (GExpr.lit 2))))
      "i" := by simpa [AvoidsVar, GExpr.freeVars] using ⟨hppi, hw4i⟩
  have hphS : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) (GExpr.div w4E (GExpr.lit 2))))
      "S" := by simpa [AvoidsVar, GExpr.freeVars] using ⟨hppS, hw4S⟩
  have hphb : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) (GExpr.div w4E (GExpr.lit 2))))
      "b" := by simpa [AvoidsVar, GExpr.freeVars] using ⟨hppb, hw4b⟩
  have hphL : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) (GExpr.div w4E (GExpr.lit 2))))
      "mL" := by simpa [AvoidsVar, GExpr.freeVars] using ⟨hppmL, hw4mL⟩
  have hphH : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) (GExpr.div w4E (GExpr.lit 2))))
      "mH" := by simpa [AvoidsVar, GExpr.freeVars] using ⟨hppmH, hw4mH⟩
  -- the two identical cascades
  have hc : dSafe dim off
      (cxCascadeOn w4E (GExpr.lit 3) (valAtE resE (GExpr.mul jE w4E)) (GExpr.lit 1) addrE)
      env aenv :=
    cxCascadeOn_dSafe dim off W4 3
      (resE.eval env aenv + (3 * (jE.eval env aenv * W4) + 1)) 1 AD
      w4E (GExpr.lit 3) (valAtE resE (GExpr.mul jE w4E)) (GExpr.lit 1) addrE env aenv
      hw4 rfl (by simp [valAtE, GExpr.eval, hw4]) rfl hadr
      (by simp [AvoidsVar, GExpr.freeVars]) hcasA (by simp [AvoidsVar, GExpr.freeVars])
      hadri hd hcas
  -- the lookup, at either table offset
  have hlk : ∀ tE : GExpr,
      dSafe dim off
        (Circ.expand envD 2
          (Circ.call "lookupPP"
            [w4E, GExpr.add fE (GExpr.lit 1), addrE, ppE, accE, GExpr.lit 3, tE])) env aenv :=
    fun tE => lookupOn_dSafe dim off W4 (F + 1) AD PP AC 3
      w4E (GExpr.add fE (GExpr.lit 1)) addrE ppE accE (GExpr.lit 3) tE env aenv
      hw4 (by simp [GExpr.eval, hf]) hadr hpp hacc rfl
      hadri hadrS hppi hppS hppj hF1S haccS haccj
      (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
      hd hW4 hppcap hadcap hdisj hout hsep
  -- the release sweep
  have hmx : dSafe dim off
      (mxSweepOn (GExpr.add fE (GExpr.lit 1)) accE (GExpr.lit 3)) env aenv :=
    mxSweepOn_dSafe dim off (F + 1) AC 3 _ accE (GExpr.lit 3) env aenv
      (by simp [GExpr.eval, hf]) hacc rfl hF1k hacck
      (by simp [AvoidsVar, GExpr.freeVars]) hd hout
  refine dSafe_seq_of rfl rfl rfl hc (dSafe_seq_of rfl rfl rfl (hlk _)
    (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl hmx
      (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_
        (dSafe_seq_of rfl rfl rfl ?_ hc))))))
  · show dSafe dim (off + accE.eval env aenv) (modAddSubOn fE cbE) env aenv
    rw [hacc]
    exact modAddSubOn_dSafe dim (off + AC) F fE cbE env aenv hf hfk hd
      (fun i hi => by have := haccband i hi; omega)
  · show dSafe dim (off + accE.eval env aenv) (modAddBackOn fE truncE cbE) env aenv
    rw [hacc]
    exact modAddBackOn_dSafe dim (off + AC) F fE truncE cbE env aenv hf hfb hfk hd
      (fun i hi => by have := haccband i hi; omega)
  · -- the conditional comparison
    refine ⟨?_, ?_⟩
    · simp only [GExpr.eval, hf]; omega
    · refine dSafe_seq_of rfl rfl rfl (hlk _) (dSafe_seq_of rfl rfl rfl ?_ hmx)
      show dSafe dim (off + accE.eval env aenv)
        (gidneyCompareOn (GExpr.add fE (GExpr.lit 1)) cbE) env aenv
      rw [hacc]
      exact gidneyCompareOn_dSafe dim (off + AC) (F + 1) _ cbE env aenv
        (by simp [GExpr.eval, hf]) hF1k hd (by omega)
        (fun i hi => by have := haccband i hi; omega)
  · -- the vent
    exact ventOn_dSafe dim off W4 (F + 1) AD PP (PP + 2 ^ (W4 / 2)) AC 3
      w4E (GExpr.add fE (GExpr.lit 1)) addrE ppE _ (GExpr.mul tOffE (GExpr.lit 4096)) accE
      (GExpr.lit 3) env aenv
      hw4 (by simp [GExpr.eval, hf]) hadr hpp (by simp [GExpr.eval, hpp, hw4]) hacc rfl
      hw4b hw4i hw4S hw4mL hadri hadrS hppi hppS hppb hppmL hppmH
      hphi hphS hphb hphL hphH haccb (by simp [AvoidsVar, GExpr.freeVars])
      hd hNlo hNhi hvplcap hvphcap hvadrlo hvadrhi hvdlo hvdhi hout hvflip

/-! ### §13d. ★★★★★ `gUnloop3Step`'s WIRE CONDITIONS, ∀ LAYOUT

Ten limbs — `gLoop4Step`'s eight plus a second cascade pair: one on the `dlog` register (outermost)
and one on `res`.  The lookup and the vent run at address width `2·w3`, so the vent's two halves are
`2^(2·w3/2) = 2^w3` and `2^(2·w3 − 2·w3/2) = 2^w3` wide.  The band hypotheses are stated in `W3` and
converted at the call site, so a caller never has to reason about `2 * W3 / 2`. -/

theorem gUnloop3StepOn_dSafe
    (dim off W3 L AD PP HP : Nat)
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hw3 : w3E.eval env aenv = W3) (hell : ellE.eval env aenv = L)
    (hadr : addrE.eval env aenv = AD) (hpp : ppE.eval env aenv = PP)
    (hhelp : helpE.eval env aenv = HP)
    -- non-capture
    (hw3b : AvoidsVar w3E "b") (hw3i : AvoidsVar w3E "i") (hw3S : AvoidsVar w3E "S")
    (hw3mL : AvoidsVar w3E "mL") (hw3mH : AvoidsVar w3E "mH")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppj : AvoidsVar ppE "jOut")
    (hppb : AvoidsVar ppE "b") (hppmL : AvoidsVar ppE "mL") (hppmH : AvoidsVar ppE "mH")
    (hellS : AvoidsVar ellE "S") (hellk : AvoidsVar ellE "k") (hellb : AvoidsVar ellE "b")
    (hhS : AvoidsVar helpE "S") (hhj : AvoidsVar helpE "jOut") (hhk : AvoidsVar helpE "k")
    (hhb : AvoidsVar helpE "b")
    (hcasA1 : AvoidsVar (valAtE dlogE (GExpr.mul jE w3E)) "i")
    (hcasA2 : AvoidsVar (valAtE resE (GExpr.mul kE w3E)) "i")
    -- bands
    (hd : 0 < dim) (hW3 : 0 < W3) (hL : 1 ≤ L)
    (hppcap : off + PP + 2 ^ (2 * W3) ≤ dim) (hadcap : off + AD + 2 * W3 ≤ dim)
    (hdisj : PP + 2 ^ (2 * W3) ≤ AD ∨ AD + 2 * W3 ≤ PP)
    (hout : ∀ j, j < L + 1 → off + (HP + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ (2 * W3) → j < L + 1 → PP + S ≠ HP + 3 * j)
    (hhelpband : ∀ i, i ≤ L + 1 → off + HP + (3 * i + 2) < dim)
    (hcifg : off + (3 * (L + 1) + 2) < dim)
    (hcas1 : ∀ i, i < W3 →
      off + (dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + W3 + 1 * i) < dim
      ∧ dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1) + 3 * i ≠ AD + W3 + 1 * i)
    (hcas2 : ∀ i, i < W3 →
      off + (resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1) + 3 * i ≠ AD + 1 * i)
    -- the vent's bands, at half-width `W3`
    (hvplcap : off + PP + 2 ^ W3 ≤ dim)
    (hvphcap : off + (PP + 2 ^ W3) + 2 ^ W3 ≤ dim)
    (hvadrlo : off + AD + W3 ≤ dim) (hvadrhi : off + (AD + W3) + W3 ≤ dim)
    (hvdlo : PP + 2 ^ W3 ≤ AD ∨ AD + W3 ≤ PP)
    (hvdhi : (PP + 2 ^ W3) + 2 ^ W3 ≤ AD + W3 ∨ (AD + W3) + W3 ≤ PP + 2 ^ W3)
    (hvflip : ∀ mL mH, mL < 2 ^ W3 → mH < 2 ^ W3 →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ W3) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ W3) + mH) :
    dSafe dim off
      (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE)
      env aenv := by
  rw [gUnloop3Step_factors]
  -- the two half-width identities the vent is stated at
  have e1 : 2 * W3 / 2 = W3 := by omega
  have e2 : 2 * W3 - 2 * W3 / 2 = W3 := by omega
  -- derived non-capture facts for the composite argument expressions
  have hL1S : AvoidsVar (GExpr.add ellE (GExpr.lit 1)) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using hellS
  have hL1k : AvoidsVar (GExpr.add ellE (GExpr.lit 1)) "k" := by
    simpa [AvoidsVar, GExpr.freeVars] using hellk
  have hphi : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "i" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppi, hw3i⟩
  have hphS : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppS, hw3S⟩
  have hphb : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "b" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppb, hw3b⟩
  have hphL : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "mL" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppmL, hw3mL⟩
  have hphH : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "mH" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppmH, hw3mH⟩
  -- the `dlog`-side cascade (outermost pair) and the `res`-side cascade (inner pair)
  have hc1 : dSafe dim off
      (cxCascadeOn w3E (GExpr.lit 3) (valAtE dlogE (GExpr.mul jE w3E)) (GExpr.lit 1)
        (GExpr.add addrE w3E)) env aenv :=
    cxCascadeOn_dSafe dim off W3 3
      (dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1)) 1 (AD + W3)
      w3E (GExpr.lit 3) (valAtE dlogE (GExpr.mul jE w3E)) (GExpr.lit 1) (GExpr.add addrE w3E)
      env aenv hw3 rfl (by simp [valAtE, GExpr.eval, hw3]) rfl
      (by simp [GExpr.eval, hadr, hw3])
      (by simp [AvoidsVar, GExpr.freeVars]) hcasA1 (by simp [AvoidsVar, GExpr.freeVars])
      (by simpa [AvoidsVar, GExpr.freeVars] using ⟨hadri, hw3i⟩) hd hcas1
  have hc2 : dSafe dim off
      (cxCascadeOn w3E (GExpr.lit 3) (valAtE resE (GExpr.mul kE w3E)) (GExpr.lit 1) addrE)
      env aenv :=
    cxCascadeOn_dSafe dim off W3 3
      (resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1)) 1 AD
      w3E (GExpr.lit 3) (valAtE resE (GExpr.mul kE w3E)) (GExpr.lit 1) addrE env aenv
      hw3 rfl (by simp [valAtE, GExpr.eval, hw3]) rfl hadr
      (by simp [AvoidsVar, GExpr.freeVars]) hcasA2 (by simp [AvoidsVar, GExpr.freeVars])
      hadri hd hcas2
  -- the lookup, at either table offset — address width `2·W3`
  have hlk : ∀ tE : GExpr,
      dSafe dim off
        (Circ.expand envD 2
          (Circ.call "lookupPP"
            [GExpr.mul (GExpr.lit 2) w3E, GExpr.add ellE (GExpr.lit 1), addrE, ppE, helpE,
             GExpr.lit 3, tE])) env aenv :=
    fun tE => lookupOn_dSafe dim off (2 * W3) (L + 1) AD PP HP 3
      (GExpr.mul (GExpr.lit 2) w3E) (GExpr.add ellE (GExpr.lit 1)) addrE ppE helpE
      (GExpr.lit 3) tE env aenv
      (by simp [GExpr.eval, hw3]) (by simp [GExpr.eval, hell]) hadr hpp hhelp rfl
      hadri hadrS hppi hppS hppj hL1S hhS hhj
      (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
      hd (by omega) hppcap hadcap hdisj hout hsep
  -- the release sweep
  have hmx : dSafe dim off
      (mxSweepOn (GExpr.add ellE (GExpr.lit 1)) helpE (GExpr.lit 3)) env aenv :=
    mxSweepOn_dSafe dim off (L + 1) HP 3 _ helpE (GExpr.lit 3) env aenv
      (by simp [GExpr.eval, hell]) hhelp rfl hL1k hhk
      (by simp [AvoidsVar, GExpr.freeVars]) hd hout
  refine dSafe_seq_of rfl rfl rfl hc1 (dSafe_seq_of rfl rfl rfl hc2
    (dSafe_seq_of rfl rfl rfl (hlk _) (dSafe_seq_of rfl rfl rfl ?_
      (dSafe_seq_of rfl rfl rfl hmx (dSafe_seq_of rfl rfl rfl ?_
        (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_
          (dSafe_seq_of rfl rfl rfl hc2 hc1))))))))
  · show dSafe dim (off + helpE.eval env aenv) (modAddSubOn ellE cbE) env aenv
    rw [hhelp]
    exact modAddSubOn_dSafe dim (off + HP) L ellE cbE env aenv hell hellk hd
      (fun i hi => by have := hhelpband i hi; omega)
  · show dSafe dim (off + helpE.eval env aenv) (modAddBackOn ellE modE cbE) env aenv
    rw [hhelp]
    exact modAddBackOn_dSafe dim (off + HP) L ellE modE cbE env aenv hell hellb hellk hd
      (fun i hi => by have := hhelpband i hi; omega)
  · -- the conditional comparison
    refine ⟨?_, ?_⟩
    · simp only [GExpr.eval, hell]; omega
    · refine dSafe_seq_of rfl rfl rfl (hlk _) (dSafe_seq_of rfl rfl rfl ?_ hmx)
      show dSafe dim (off + helpE.eval env aenv)
        (gidneyCompareOn (GExpr.add ellE (GExpr.lit 1)) cbE) env aenv
      rw [hhelp]
      exact gidneyCompareOn_dSafe dim (off + HP) (L + 1) _ cbE env aenv
        (by simp [GExpr.eval, hell]) hL1k hd (by omega)
        (fun i hi => by have := hhelpband i hi; omega)
  · -- the vent
    exact ventOn_dSafe dim off (2 * W3) (L + 1) AD PP (PP + 2 ^ W3) HP 3
      (GExpr.mul (GExpr.lit 2) w3E) (GExpr.add ellE (GExpr.lit 1)) addrE ppE
      (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E))
      (GExpr.mul ventE (GExpr.lit 4096)) helpE (GExpr.lit 3) env aenv
      (by simp [GExpr.eval, hw3]) (by simp [GExpr.eval, hell]) hadr hpp
      (by simp [GExpr.eval, hpp, hw3]) hhelp rfl
      (by simpa [AvoidsVar, GExpr.freeVars] using hw3b)
      (by simpa [AvoidsVar, GExpr.freeVars] using hw3i)
      (by simpa [AvoidsVar, GExpr.freeVars] using hw3S)
      (by simpa [AvoidsVar, GExpr.freeVars] using hw3mL)
      hadri hadrS hppi hppS hppb hppmL hppmH
      hphi hphS hphb hphL hphH hhb (by simp [AvoidsVar, GExpr.freeVars])
      hd (by omega) (by omega)
      (by rw [e1]; exact hvplcap) (by rw [e2]; exact hvphcap)
      (by rw [e1]; exact hvadrlo) (by rw [e2, e1]; exact hvadrhi)
      (by rw [e1]; exact hvdlo) (by rw [e2, e1]; exact hvdhi)
      hout (by rw [e2, e1]; exact hvflip)

/-! ### §13e. ★★★★★ THE TWO CHANNELS, ∀ LAYOUT

`dFrag` (§13b) says the gadget is in the fragment; `dSafe` (§13c/§13d) says every wire it touches is
in range.  §8 of `CircMzFragment` turns that pair into a lowering plus a `pureOf → pureOf` channel.
The obligation stays where it belongs: the channel takes `dSafe` as a hypothesis and the `…_of_bands`
form below discharges it from the layout bands, so a caller with a concrete layout never has to
mention `dSafe` at all.

⚠ READ THE HEADER OF §13 AND `DensityStepChannels` §7 BEFORE QUOTING THESE.  They are sound
statements about the LOWERED circuit.  The `cif` in both gadgets guards on an ABSOLUTE slot index
while the flag it means to read was measured inside `embed`; on this rail those are different wires,
and `deferred_guard_ignores_the_outcome` proves the lowered guard cannot see the outcome.  Neither
theorem validates the paper's conditional lookup/comparison. -/

theorem gLoop4StepOn_channel (dim off : Nat) (hd : 0 < dim)
    (w4E fE truncE resE accE addrE ppE jE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE) env aenv) :
    ∃ C : BaseCom dim,
      (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE).toBaseCom aenv dim env off
        = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE) env f) :=
  dFrag_channel_dSem dim hd _ (gLoop4StepOn_dFrag _ _ _ _ _ _ _ _ _ _) aenv env off hsafe

theorem gUnloop3StepOn_channel (dim off : Nat) (hd : 0 < dim)
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE) env aenv) :
    ∃ C : BaseCom dim,
      (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE).toBaseCom
          aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE)
              env f) :=
  dFrag_channel_dSem dim hd _ (gUnloop3StepOn_dFrag _ _ _ _ _ _ _ _ _ _ _ _ _) aenv env off hsafe

/-- ★★★★★ **`gLoop4Step`'s CHANNEL FROM THE BANDS ALONE** — `dSafe` never appears in the statement,
so a caller supplies register positions and range facts and gets the lowering back. -/
theorem gLoop4StepOn_channel_of_bands
    (dim off W4 F AD PP AC : Nat)
    (w4E fE truncE resE accE addrE ppE jE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hw4 : w4E.eval env aenv = W4) (hf : fE.eval env aenv = F)
    (hadr : addrE.eval env aenv = AD) (hpp : ppE.eval env aenv = PP)
    (hacc : accE.eval env aenv = AC)
    (hw4b : AvoidsVar w4E "b") (hw4i : AvoidsVar w4E "i") (hw4S : AvoidsVar w4E "S")
    (hw4mL : AvoidsVar w4E "mL") (hw4mH : AvoidsVar w4E "mH")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppj : AvoidsVar ppE "jOut")
    (hppb : AvoidsVar ppE "b") (hppmL : AvoidsVar ppE "mL") (hppmH : AvoidsVar ppE "mH")
    (hfS : AvoidsVar fE "S") (hfk : AvoidsVar fE "k") (hfb : AvoidsVar fE "b")
    (haccS : AvoidsVar accE "S") (haccj : AvoidsVar accE "jOut") (hacck : AvoidsVar accE "k")
    (haccb : AvoidsVar accE "b")
    (hcasA : AvoidsVar (valAtE resE (GExpr.mul jE w4E)) "i")
    (hd : 0 < dim) (hW4 : 0 < W4) (hF : 1 ≤ F)
    (hppcap : off + PP + 2 ^ W4 ≤ dim) (hadcap : off + AD + W4 ≤ dim)
    (hdisj : PP + 2 ^ W4 ≤ AD ∨ AD + W4 ≤ PP)
    (hout : ∀ j, j < F + 1 → off + (AC + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ W4 → j < F + 1 → PP + S ≠ AC + 3 * j)
    (haccband : ∀ i, i ≤ F + 1 → off + AC + (3 * i + 2) < dim)
    (hcifg : off + (3 * (F + 1) + 2) < dim)
    (hcas : ∀ i, i < W4 →
      off + (resE.eval env aenv + (3 * (jE.eval env aenv * W4) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ resE.eval env aenv + (3 * (jE.eval env aenv * W4) + 1) + 3 * i ≠ AD + 1 * i)
    (hNlo : 0 < W4 / 2) (hNhi : 0 < W4 - W4 / 2)
    (hvplcap : off + PP + 2 ^ (W4 / 2) ≤ dim)
    (hvphcap : off + (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ dim)
    (hvadrlo : off + AD + W4 / 2 ≤ dim)
    (hvadrhi : off + (AD + W4 / 2) + (W4 - W4 / 2) ≤ dim)
    (hvdlo : PP + 2 ^ (W4 / 2) ≤ AD ∨ AD + W4 / 2 ≤ PP)
    (hvdhi : (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ AD + W4 / 2
      ∨ (AD + W4 / 2) + (W4 - W4 / 2) ≤ PP + 2 ^ (W4 / 2))
    (hvflip : ∀ mL mH, mL < 2 ^ (W4 / 2) → mH < 2 ^ (W4 - W4 / 2) →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ (W4 / 2)) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ (W4 / 2)) + mH) :
    ∃ C : BaseCom dim,
      (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE).toBaseCom aenv dim env off
        = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gLoop4StepOn w4E fE truncE resE accE addrE ppE jE tOffE cbE) env f) :=
  gLoop4StepOn_channel dim off hd w4E fE truncE resE accE addrE ppE jE tOffE cbE env aenv
    (gLoop4StepOn_dSafe dim off W4 F AD PP AC w4E fE truncE resE accE addrE ppE jE tOffE cbE
      env aenv hw4 hf hadr hpp hacc hw4b hw4i hw4S hw4mL hw4mH hadri hadrS hppi hppS hppj hppb hppmL
      hppmH hfS hfk hfb haccS haccj hacck haccb hcasA hd hW4 hF hppcap hadcap hdisj hout hsep
      haccband hcifg hcas hNlo hNhi hvplcap hvphcap hvadrlo hvadrhi hvdlo hvdhi hvflip)

/-- ★★★★★ **`gUnloop3Step`'s CHANNEL FROM THE BANDS ALONE.** -/
theorem gUnloop3StepOn_channel_of_bands
    (dim off W3 L AD PP HP : Nat)
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hw3 : w3E.eval env aenv = W3) (hell : ellE.eval env aenv = L)
    (hadr : addrE.eval env aenv = AD) (hpp : ppE.eval env aenv = PP)
    (hhelp : helpE.eval env aenv = HP)
    (hw3b : AvoidsVar w3E "b") (hw3i : AvoidsVar w3E "i") (hw3S : AvoidsVar w3E "S")
    (hw3mL : AvoidsVar w3E "mL") (hw3mH : AvoidsVar w3E "mH")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppj : AvoidsVar ppE "jOut")
    (hppb : AvoidsVar ppE "b") (hppmL : AvoidsVar ppE "mL") (hppmH : AvoidsVar ppE "mH")
    (hellS : AvoidsVar ellE "S") (hellk : AvoidsVar ellE "k") (hellb : AvoidsVar ellE "b")
    (hhS : AvoidsVar helpE "S") (hhj : AvoidsVar helpE "jOut") (hhk : AvoidsVar helpE "k")
    (hhb : AvoidsVar helpE "b")
    (hcasA1 : AvoidsVar (valAtE dlogE (GExpr.mul jE w3E)) "i")
    (hcasA2 : AvoidsVar (valAtE resE (GExpr.mul kE w3E)) "i")
    (hd : 0 < dim) (hW3 : 0 < W3) (hL : 1 ≤ L)
    (hppcap : off + PP + 2 ^ (2 * W3) ≤ dim) (hadcap : off + AD + 2 * W3 ≤ dim)
    (hdisj : PP + 2 ^ (2 * W3) ≤ AD ∨ AD + 2 * W3 ≤ PP)
    (hout : ∀ j, j < L + 1 → off + (HP + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ (2 * W3) → j < L + 1 → PP + S ≠ HP + 3 * j)
    (hhelpband : ∀ i, i ≤ L + 1 → off + HP + (3 * i + 2) < dim)
    (hcifg : off + (3 * (L + 1) + 2) < dim)
    (hcas1 : ∀ i, i < W3 →
      off + (dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + W3 + 1 * i) < dim
      ∧ dlogE.eval env aenv + (3 * (jE.eval env aenv * W3) + 1) + 3 * i ≠ AD + W3 + 1 * i)
    (hcas2 : ∀ i, i < W3 →
      off + (resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ resE.eval env aenv + (3 * (kE.eval env aenv * W3) + 1) + 3 * i ≠ AD + 1 * i)
    (hvplcap : off + PP + 2 ^ W3 ≤ dim)
    (hvphcap : off + (PP + 2 ^ W3) + 2 ^ W3 ≤ dim)
    (hvadrlo : off + AD + W3 ≤ dim) (hvadrhi : off + (AD + W3) + W3 ≤ dim)
    (hvdlo : PP + 2 ^ W3 ≤ AD ∨ AD + W3 ≤ PP)
    (hvdhi : (PP + 2 ^ W3) + 2 ^ W3 ≤ AD + W3 ∨ (AD + W3) + W3 ≤ PP + 2 ^ W3)
    (hvflip : ∀ mL mH, mL < 2 ^ W3 → mH < 2 ^ W3 →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ W3) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ W3) + mH) :
    ∃ C : BaseCom dim,
      (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE).toBaseCom
          aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE)
              env f) :=
  gUnloop3StepOn_channel dim off hd w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE cbE
    env aenv
    (gUnloop3StepOn_dSafe dim off W3 L AD PP HP w3E ellE modE dlogE resE addrE ppE helpE jE kE
      tOffE ventE cbE env aenv hw3 hell hadr hpp hhelp hw3b hw3i hw3S hw3mL hw3mH hadri hadrS
      hppi hppS hppj hppb hppmL hppmH hellS hellk hellb hhS hhj hhk hhb hcasA1 hcasA2 hd hW3 hL
      hppcap hadcap hdisj hout hsep hhelpband hcifg hcas1 hcas2 hvplcap hvphcap hvadrlo hvadrhi
      hvdlo hvdhi hvflip)

/-! ## §14. ★★★★★ THE LOOP LAYER — `gLoop4`, ∀ LAYOUT

`gLoop4`'s FROZEN body (`Gidney2025Direct.lean:999`) is EXACTLY one `forRange`, with no prologue and
no epilogue:

    forRange "j" 0 (v "W4")
      (gc "gLoop4Step" [w4, f, trunc, resBase, accBase, addrBase, ppBase,
                        j, tOff + j·(2·2^w4), cb])

So the L4 loop layer is ONE rung over a body that is already ∀-layout.

★ **FUEL 7, and why it factors.** `Circ.expand1` inlines EVERY `call` in one pass and recurses
THROUGH `forRange` bodies (`GateLang.lean:423`), so
`expand envD (n+1) (call "gLoop4" as) = forRange "j" 0 W4 (expand envD n (call "gLoop4Step" …))`.
`gLoop4StepOn` is at fuel 6 ⇒ the loop is at 7, and `gLoop4_factors` is a `rfl`.
⚠ `gLoop4On_dFrag` is SELF-CERTIFYING that 7 was enough: `dFrag (.call _ _) = false`, so a surviving
call would make it `false`.

⚠⚠ **CAPTURE IS THE NEW SIDE CONDITION AT THIS LAYER.**  `expand1` substitutes TEXTUALLY
(`d.body.substE`), so an argument expression that mentions `"j"` is CAPTURED by the loop binder —
the `gLoop1` bug shape.  The `AvoidsVar … "j"` hypotheses below are exactly that condition, and they
did not arise at the step layer because a step has no binder of its own. -/

def gLoop4On (w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE : GExpr) : Circ :=
  Circ.expand envD 7
    (Circ.call "gLoop4" [w4E, bigW4E, fE, truncE, resE, accE, addrE, ppE, tOffE, cbE])

/-- ★★★★★ **THE FACTORS EQUATION FOR THE LOOP** — by `rfl`, so this is the frozen AST, and the
per-iteration table offset `tOff + j·2^(w4+1)` is the one the program actually passes. -/
theorem gLoop4_factors (w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE : GExpr) :
    gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE
      = Circ.forRange "j" (GExpr.lit 0) bigW4E
          (gLoop4StepOn w4E fE truncE resE accE addrE ppE (GExpr.var "j")
            (GExpr.add tOffE
              (GExpr.mul (GExpr.var "j")
                (GExpr.mul (GExpr.lit 2) (GExpr.pow (GExpr.lit 2) w4E)))) cbE) := rfl

theorem gLoop4On_dFrag (w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE : GExpr) :
    dFrag (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) = true := by
  rw [gLoop4_factors, dFrag_forRange_iff]
  exact gLoop4StepOn_dFrag _ _ _ _ _ _ _ _ _ _

/-- ★★★★★ **THE WHOLE LOOP-4 LAYER'S WIRE CONDITIONS, ∀ LAYOUT.**

Every band that does not mention the loop index is carried unchanged from the step; the ONE that
does — `hcas`, the cascade that copies window `j` of `Q_result` onto the address — becomes a
`∀ k < BW4`.  ★ That is the honest shape: the loop reads a DIFFERENT window each iteration, so a
single band could not have covered it, and a `∀ k` without the `k < BW4` bound would be the vacuity
shape this codebase keeps finding. -/
theorem gLoop4On_dSafe
    (dim off W4 BW4 F RS AD PP AC : Nat)
    (w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hw4 : w4E.eval env aenv = W4) (hbw : bigW4E.eval env aenv = BW4)
    (hf : fE.eval env aenv = F) (hres : resE.eval env aenv = RS)
    (hadr : addrE.eval env aenv = AD) (hpp : ppE.eval env aenv = PP)
    (hacc : accE.eval env aenv = AC)
    -- ⚠ non-capture w.r.t. the LOOP BINDER "j" — new at this layer
    (hw4Lj : AvoidsVar w4E "j") (hfLj : AvoidsVar fE "j") (hresLj : AvoidsVar resE "j")
    (haccLj : AvoidsVar accE "j") (hadrLj : AvoidsVar addrE "j") (hppLj : AvoidsVar ppE "j")
    -- non-capture w.r.t. the step's own binders
    (hw4b : AvoidsVar w4E "b") (hw4i : AvoidsVar w4E "i") (hw4S : AvoidsVar w4E "S")
    (hw4mL : AvoidsVar w4E "mL") (hw4mH : AvoidsVar w4E "mH")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppjO : AvoidsVar ppE "jOut")
    (hppb : AvoidsVar ppE "b") (hppmL : AvoidsVar ppE "mL") (hppmH : AvoidsVar ppE "mH")
    (hfS : AvoidsVar fE "S") (hfk : AvoidsVar fE "k") (hfb : AvoidsVar fE "b")
    (haccS : AvoidsVar accE "S") (haccjO : AvoidsVar accE "jOut") (hacck : AvoidsVar accE "k")
    (haccb : AvoidsVar accE "b") (hresi : AvoidsVar resE "i")
    -- bands, all independent of the loop index
    (hd : 0 < dim) (hW4 : 0 < W4) (hF : 1 ≤ F)
    (hppcap : off + PP + 2 ^ W4 ≤ dim) (hadcap : off + AD + W4 ≤ dim)
    (hdisj : PP + 2 ^ W4 ≤ AD ∨ AD + W4 ≤ PP)
    (hout : ∀ j, j < F + 1 → off + (AC + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ W4 → j < F + 1 → PP + S ≠ AC + 3 * j)
    (haccband : ∀ i, i ≤ F + 1 → off + AC + (3 * i + 2) < dim)
    (hcifg : off + (3 * (F + 1) + 2) < dim)
    -- …and the ONE that is per-iteration
    (hcas : ∀ k, k < BW4 → ∀ i, i < W4 →
      off + (RS + (3 * (k * W4) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ RS + (3 * (k * W4) + 1) + 3 * i ≠ AD + 1 * i)
    (hNlo : 0 < W4 / 2) (hNhi : 0 < W4 - W4 / 2)
    (hvplcap : off + PP + 2 ^ (W4 / 2) ≤ dim)
    (hvphcap : off + (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ dim)
    (hvadrlo : off + AD + W4 / 2 ≤ dim)
    (hvadrhi : off + (AD + W4 / 2) + (W4 - W4 / 2) ≤ dim)
    (hvdlo : PP + 2 ^ (W4 / 2) ≤ AD ∨ AD + W4 / 2 ≤ PP)
    (hvdhi : (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ AD + W4 / 2
      ∨ (AD + W4 / 2) + (W4 - W4 / 2) ≤ PP + 2 ^ (W4 / 2))
    (hvflip : ∀ mL mH, mL < 2 ^ (W4 / 2) → mH < 2 ^ (W4 - W4 / 2) →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ (W4 / 2)) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ (W4 / 2)) + mH) :
    dSafe dim off (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env aenv := by
  rw [gLoop4_factors]
  refine dSafe_forRange_of hd (fun k hk => ?_)
  have hkB : k < BW4 := by
    have h0 : k < bigW4E.eval env aenv - (GExpr.lit 0).eval env aenv := hk
    simp only [GExpr.eval, hbw] at h0
    omega
  -- ★ transport every value equation under the binder — this is what `AvoidsVar … "j"` buys
  have e4 : w4E.eval (("j", (0 : Nat) + k) :: env) aenv = W4 := by
    rw [eval_cons_of_avoids w4E hw4Lj env aenv ((0 : Nat) + k), hw4]
  have ef : fE.eval (("j", (0 : Nat) + k) :: env) aenv = F := by
    rw [eval_cons_of_avoids fE hfLj env aenv ((0 : Nat) + k), hf]
  have eres : resE.eval (("j", (0 : Nat) + k) :: env) aenv = RS := by
    rw [eval_cons_of_avoids resE hresLj env aenv ((0 : Nat) + k), hres]
  have eadr : addrE.eval (("j", (0 : Nat) + k) :: env) aenv = AD := by
    rw [eval_cons_of_avoids addrE hadrLj env aenv ((0 : Nat) + k), hadr]
  have epp : ppE.eval (("j", (0 : Nat) + k) :: env) aenv = PP := by
    rw [eval_cons_of_avoids ppE hppLj env aenv ((0 : Nat) + k), hpp]
  have eacc : accE.eval (("j", (0 : Nat) + k) :: env) aenv = AC := by
    rw [eval_cons_of_avoids accE haccLj env aenv ((0 : Nat) + k), hacc]
  have ej : (GExpr.var "j").eval (("j", (0 : Nat) + k) :: env) aenv = k := by
    simp [GExpr.eval]
  exact gLoop4StepOn_dSafe dim off W4 F AD PP AC w4E fE truncE resE accE addrE ppE
    (GExpr.var "j")
    (GExpr.add tOffE
      (GExpr.mul (GExpr.var "j") (GExpr.mul (GExpr.lit 2) (GExpr.pow (GExpr.lit 2) w4E)))) cbE
    (("j", (0 : Nat) + k) :: env) aenv
    e4 ef eadr epp eacc
    hw4b hw4i hw4S hw4mL hw4mH hadri hadrS hppi hppS hppjO hppb hppmL hppmH
    hfS hfk hfb haccS haccjO hacck haccb
    (by simpa [AvoidsVar, GExpr.freeVars, valAtE] using ⟨hresi, hw4i⟩)
    hd hW4 hF hppcap hadcap hdisj hout hsep haccband hcifg
    (fun i hi => by rw [eres, ej]; exact hcas k hkB i hi)
    hNlo hNhi hvplcap hvphcap hvadrlo hvadrhi hvdlo hvdhi hvflip

/-! ### §14b. THE LOOP'S CHANNEL

⚠ Same standing caveat as §13e: the step's `cif` guards on an absolute slot while its flag was
measured inside `embed`, so this is a sound statement about the LOWERED loop and does not validate
the paper's conditional comparison.  What it DOES add over §13e is that the statement now covers the
whole loop — every iteration, at one device width. -/

theorem gLoop4On_channel (dim off : Nat) (hd : 0 < dim)
    (w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env aenv) :
    ∃ C : BaseCom dim,
      (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE).toBaseCom aenv dim env off
        = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env f) :=
  dFrag_channel_dSem dim hd _ (gLoop4On_dFrag _ _ _ _ _ _ _ _ _ _) aenv env off hsafe

/-- ★★★★★ **THE LOOP'S CHANNEL FROM THE BANDS ALONE.**  ★ Proved with `assumption` rather than a
positional application: the hypothesis names here match `gLoop4On_dSafe`'s, so `assumption` matches
each obligation BY TYPE.  That is deliberate — a positional re-listing of a 45-hypothesis bundle
drifts silently when the callee's signature changes, which is exactly how
`gLoop4StepOn_channel_of_bands` broke once. -/
theorem gLoop4On_channel_of_bands
    (dim off W4 BW4 F RS AD PP AC : Nat)
    (w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hw4 : w4E.eval env aenv = W4) (hbw : bigW4E.eval env aenv = BW4)
    (hf : fE.eval env aenv = F) (hres : resE.eval env aenv = RS)
    (hadr : addrE.eval env aenv = AD) (hpp : ppE.eval env aenv = PP)
    (hacc : accE.eval env aenv = AC)
    (hw4Lj : AvoidsVar w4E "j") (hfLj : AvoidsVar fE "j") (hresLj : AvoidsVar resE "j")
    (haccLj : AvoidsVar accE "j") (hadrLj : AvoidsVar addrE "j") (hppLj : AvoidsVar ppE "j")
    (hw4b : AvoidsVar w4E "b") (hw4i : AvoidsVar w4E "i") (hw4S : AvoidsVar w4E "S")
    (hw4mL : AvoidsVar w4E "mL") (hw4mH : AvoidsVar w4E "mH")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppjO : AvoidsVar ppE "jOut")
    (hppb : AvoidsVar ppE "b") (hppmL : AvoidsVar ppE "mL") (hppmH : AvoidsVar ppE "mH")
    (hfS : AvoidsVar fE "S") (hfk : AvoidsVar fE "k") (hfb : AvoidsVar fE "b")
    (haccS : AvoidsVar accE "S") (haccjO : AvoidsVar accE "jOut") (hacck : AvoidsVar accE "k")
    (haccb : AvoidsVar accE "b") (hresi : AvoidsVar resE "i")
    (hd : 0 < dim) (hW4 : 0 < W4) (hF : 1 ≤ F)
    (hppcap : off + PP + 2 ^ W4 ≤ dim) (hadcap : off + AD + W4 ≤ dim)
    (hdisj : PP + 2 ^ W4 ≤ AD ∨ AD + W4 ≤ PP)
    (hout : ∀ j, j < F + 1 → off + (AC + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ W4 → j < F + 1 → PP + S ≠ AC + 3 * j)
    (haccband : ∀ i, i ≤ F + 1 → off + AC + (3 * i + 2) < dim)
    (hcifg : off + (3 * (F + 1) + 2) < dim)
    (hcas : ∀ k, k < BW4 → ∀ i, i < W4 →
      off + (RS + (3 * (k * W4) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ RS + (3 * (k * W4) + 1) + 3 * i ≠ AD + 1 * i)
    (hNlo : 0 < W4 / 2) (hNhi : 0 < W4 - W4 / 2)
    (hvplcap : off + PP + 2 ^ (W4 / 2) ≤ dim)
    (hvphcap : off + (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ dim)
    (hvadrlo : off + AD + W4 / 2 ≤ dim)
    (hvadrhi : off + (AD + W4 / 2) + (W4 - W4 / 2) ≤ dim)
    (hvdlo : PP + 2 ^ (W4 / 2) ≤ AD ∨ AD + W4 / 2 ≤ PP)
    (hvdhi : (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ AD + W4 / 2
      ∨ (AD + W4 / 2) + (W4 - W4 / 2) ≤ PP + 2 ^ (W4 / 2))
    (hvflip : ∀ mL mH, mL < 2 ^ (W4 / 2) → mH < 2 ^ (W4 - W4 / 2) →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ (W4 / 2)) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ (W4 / 2)) + mH) :
    ∃ C : BaseCom dim,
      (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE).toBaseCom aenv dim env off
        = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env f) := by
  refine gLoop4On_channel dim off hd w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE env aenv ?_
  apply gLoop4On_dSafe dim off W4 BW4 F RS AD PP AC
    w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE env aenv
  all_goals assumption

/-! ### §14c. ⚠ WHAT `dSafe` AT THIS LAYER CANNOT SEE — an attributable control

The per-iteration TABLE OFFSET `tOff + j·2^(w4+1)` is the only argument that varies with `j` besides
the window index, and NO hypothesis of `gLoop4On_dSafe` mentions `tOffE`.  That is correct — a table
offset addresses classical data, not wires — but it means the wire conditions would be satisfied
just as well by a loop that read the SAME cube every iteration.  Stated, so nobody reads §14 as
certifying the table walk. -/

theorem loop4_dSafe_ignores_the_table_offset
    (dim off W4 BW4 F RS AD PP AC : Nat)
    (w4E bigW4E fE truncE resE accE addrE ppE tOffE tOffE' cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (h : dSafe dim off (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env aenv)
    (hd : 0 < dim) (hbw : bigW4E.eval env aenv = BW4)
    (hw4 : w4E.eval env aenv = W4) (hf : fE.eval env aenv = F)
    (hres : resE.eval env aenv = RS) (hadr : addrE.eval env aenv = AD)
    (hpp : ppE.eval env aenv = PP) (hacc : accE.eval env aenv = AC)
    (hw4Lj : AvoidsVar w4E "j") (hfLj : AvoidsVar fE "j") (hresLj : AvoidsVar resE "j")
    (haccLj : AvoidsVar accE "j") (hadrLj : AvoidsVar addrE "j") (hppLj : AvoidsVar ppE "j")
    (hw4b : AvoidsVar w4E "b") (hw4i : AvoidsVar w4E "i") (hw4S : AvoidsVar w4E "S")
    (hw4mL : AvoidsVar w4E "mL") (hw4mH : AvoidsVar w4E "mH")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppjO : AvoidsVar ppE "jOut")
    (hppb : AvoidsVar ppE "b") (hppmL : AvoidsVar ppE "mL") (hppmH : AvoidsVar ppE "mH")
    (hfS : AvoidsVar fE "S") (hfk : AvoidsVar fE "k") (hfb : AvoidsVar fE "b")
    (haccS : AvoidsVar accE "S") (haccjO : AvoidsVar accE "jOut") (hacck : AvoidsVar accE "k")
    (haccb : AvoidsVar accE "b") (hresi : AvoidsVar resE "i")
    (hW4 : 0 < W4) (hF : 1 ≤ F)
    (hppcap : off + PP + 2 ^ W4 ≤ dim) (hadcap : off + AD + W4 ≤ dim)
    (hdisj : PP + 2 ^ W4 ≤ AD ∨ AD + W4 ≤ PP)
    (hout : ∀ j, j < F + 1 → off + (AC + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ W4 → j < F + 1 → PP + S ≠ AC + 3 * j)
    (haccband : ∀ i, i ≤ F + 1 → off + AC + (3 * i + 2) < dim)
    (hcifg : off + (3 * (F + 1) + 2) < dim)
    (hcas : ∀ k, k < BW4 → ∀ i, i < W4 →
      off + (RS + (3 * (k * W4) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ RS + (3 * (k * W4) + 1) + 3 * i ≠ AD + 1 * i)
    (hNlo : 0 < W4 / 2) (hNhi : 0 < W4 - W4 / 2)
    (hvplcap : off + PP + 2 ^ (W4 / 2) ≤ dim)
    (hvphcap : off + (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ dim)
    (hvadrlo : off + AD + W4 / 2 ≤ dim)
    (hvadrhi : off + (AD + W4 / 2) + (W4 - W4 / 2) ≤ dim)
    (hvdlo : PP + 2 ^ (W4 / 2) ≤ AD ∨ AD + W4 / 2 ≤ PP)
    (hvdhi : (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ AD + W4 / 2
      ∨ (AD + W4 / 2) + (W4 - W4 / 2) ≤ PP + 2 ^ (W4 / 2))
    (hvflip : ∀ mL mH, mL < 2 ^ (W4 / 2) → mH < 2 ^ (W4 - W4 / 2) →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ (W4 / 2)) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ (W4 / 2)) + mH) :
    dSafe dim off (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE' cbE) env aenv :=
  gLoop4On_dSafe dim off W4 BW4 F RS AD PP AC w4E bigW4E fE truncE resE accE addrE ppE tOffE' cbE
    env aenv hw4 hbw hf hres hadr hpp hacc hw4Lj hfLj hresLj haccLj hadrLj hppLj
    hw4b hw4i hw4S hw4mL hw4mH hadri hadrS hppi hppS hppjO hppb hppmL hppmH
    hfS hfk hfb haccS haccjO hacck haccb hresi hd hW4 hF hppcap hadcap hdisj hout hsep
    haccband hcifg hcas hNlo hNhi hvplcap hvphcap hvadrlo hvadrhi hvdlo hvdhi hvflip

/-! ## §15. THE THREE LIMBS `gLoop3` / `gUnloop3` NEED THAT `gLoop4` DID NOT

A survey before deriving: of the eleven distinct limbs in the two L3 loops, EIGHT already have
∀-layout forms — `cxCascadeOn`, `lookupOn`, `mxSweepOn`, `ventOn`, `gLoop3StepOn`,
`gUnloop3StepOn` (and, inside those, the whole adder and compare columns).  Three do not, and all
three are small and reuse rules that already exist:

| limb | frozen body | reuses |
|---|---|---|
| `mzDescending` | `forRange "k" 0 W (mz (base + stride·((W−1)−k)))` | `dSafe_mz` / `dFrag_mz` — `mxSweepOn` minus the `H` |
| `accYSwapG` | three `cxCascade`s, middle one transposed | `cxCascadeOn_dSafe` ×3 |
| `ventCorrectAt` | `forRange "b" 0 width (cif (mBase + stride·b) (Z (tgt + tstride·b)))` | `dSafe_cif_iff` + `dSafe_Rz_iff` |

⚠ `mzDescending` is Z-basis and `mxDescending` is X-basis, and the frozen program uses BOTH for
different sites (`del_by_equal_to` vs `mx_rz`).  They are separate gadgets on purpose; this section
does not merge them. -/

/-- `mzDescending`'s body at arbitrary arguments — the Z-BASIS release sweep. -/
def mzSweepOn (WE bE sE cbE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "mzDescending" [WE, bE, sE, cbE])

theorem mzSweepOn_shape (WE bE sE cbE : GExpr) :
    mzSweepOn WE bE sE cbE =
      Circ.forRange "k" (GExpr.lit 0) WE
        (Circ.mz (GExpr.add bE
          (GExpr.mul sE (GExpr.sub (GExpr.sub WE (GExpr.lit 1)) (GExpr.var "k"))))) := rfl

theorem mzSweepOn_dSafe (dim off W B S : Nat) (WE bE sE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hWv : WE.eval env aenv = W) (hbv : bE.eval env aenv = B) (hsv : sE.eval env aenv = S)
    (hWk : AvoidsVar WE "k") (hbk : AvoidsVar bE "k") (hsk : AvoidsVar sE "k")
    (hd : 0 < dim)
    (hband : ∀ m, m < W → off + (B + S * m) < dim) :
    dSafe dim off (mzSweepOn WE bE sE cbE) env aenv := by
  rw [mzSweepOn_shape]
  have hW1 : ∀ v : Nat, WE.eval (("k", v) :: env) aenv = W := by
    intro v; rw [eval_cons_of_avoids WE hWk env aenv v, hWv]
  have hB1 : ∀ v : Nat, bE.eval (("k", v) :: env) aenv = B := by
    intro v; rw [eval_cons_of_avoids bE hbk env aenv v, hbv]
  have hS1 : ∀ v : Nat, sE.eval (("k", v) :: env) aenv = S := by
    intro v; rw [eval_cons_of_avoids sE hsk env aenv v, hsv]
  refine dSafe_forRange_of hd (fun k hk => ?_)
  have hkW : k < W := by
    have h0 : k < GExpr.eval env aenv WE - GExpr.eval env aenv (GExpr.lit 0) := hk
    simp only [GExpr.eval, hWv] at h0
    omega
  refine dSafe_mz dim off _ _ _ ?_
  simp only [GExpr.eval, hW1, hB1, hS1]
  exact hband _ (by omega)

theorem mzSweepOn_dFrag (WE bE sE cbE : GExpr) : dFrag (mzSweepOn WE bE sE cbE) = true := by
  rw [mzSweepOn_shape, dFrag_forRange_iff]
  exact dFrag_mz _

/-- `accYSwapG`'s body at arbitrary arguments — the three-cascade transposition. -/
def accYSwapGOn (bitsE aBaseE aStrideE yBaseE yStrideE : GExpr) : Circ :=
  Circ.expand envD 2 (Circ.call "accYSwapG" [bitsE, aBaseE, aStrideE, yBaseE, yStrideE])

theorem accYSwapGOn_shape (bitsE aBaseE aStrideE yBaseE yStrideE : GExpr) :
    accYSwapGOn bitsE aBaseE aStrideE yBaseE yStrideE =
      Circ.seq (cxCascadeOn bitsE aStrideE aBaseE yStrideE yBaseE)
        (Circ.seq (cxCascadeOn bitsE yStrideE yBaseE aStrideE aBaseE)
          (cxCascadeOn bitsE aStrideE aBaseE yStrideE yBaseE)) := rfl

/-- ★★★ ONE band hypothesis serves all three cascades: the middle one only transposes the roles, so
its distinctness obligation is this one's `Ne.symm`. -/
theorem accYSwapGOn_dSafe (dim off BITS AB AS YB YS : Nat)
    (bitsE aBaseE aStrideE yBaseE yStrideE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hbits : bitsE.eval env aenv = BITS) (hab : aBaseE.eval env aenv = AB)
    (has : aStrideE.eval env aenv = AS) (hyb : yBaseE.eval env aenv = YB)
    (hys : yStrideE.eval env aenv = YS)
    (habi : AvoidsVar aBaseE "i") (hasi : AvoidsVar aStrideE "i")
    (hybi : AvoidsVar yBaseE "i") (hysi : AvoidsVar yStrideE "i")
    (hd : 0 < dim)
    (hband : ∀ i, i < BITS → off + (AB + AS * i) < dim ∧ off + (YB + YS * i) < dim
              ∧ AB + AS * i ≠ YB + YS * i) :
    dSafe dim off (accYSwapGOn bitsE aBaseE aStrideE yBaseE yStrideE) env aenv := by
  rw [accYSwapGOn_shape]
  have hfwd : dSafe dim off (cxCascadeOn bitsE aStrideE aBaseE yStrideE yBaseE) env aenv :=
    cxCascadeOn_dSafe dim off BITS AS AB YS YB bitsE aStrideE aBaseE yStrideE yBaseE env aenv
      hbits has hab hys hyb hasi habi hysi hybi hd hband
  have hbwd : dSafe dim off (cxCascadeOn bitsE yStrideE yBaseE aStrideE aBaseE) env aenv :=
    cxCascadeOn_dSafe dim off BITS YS YB AS AB bitsE yStrideE yBaseE aStrideE aBaseE env aenv
      hbits hys hyb has hab hysi hybi hasi habi hd
      (fun i hi => ⟨(hband i hi).2.1, (hband i hi).1, ((hband i hi).2.2).symm⟩)
  exact dSafe_seq_of rfl rfl rfl hfwd (dSafe_seq_of rfl rfl rfl hbwd hfwd)

theorem accYSwapGOn_dFrag (bitsE aBaseE aStrideE yBaseE yStrideE : GExpr) :
    dFrag (accYSwapGOn bitsE aBaseE aStrideE yBaseE yStrideE) = true := by
  rw [accYSwapGOn_shape]
  exact dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
    (dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _) (cxCascadeOn_dFrag _ _ _ _ _))

/-- `ventCorrectAt`'s body at arbitrary arguments — a BITWISE classically-controlled `Z`.

⚠ Its guard is a CLASSICAL SLOT (`Circ.cif`), written by a preceding `mz` whose slot index IS its
wire index.  `dSafe` bounds the slot as a wire, which is the right obligation on this rail but says
nothing about whether anything ever WROTE that slot — the defect the frozen file's own comment
records at `Gidney2025Direct.lean:1104-1110` (a mask base one wire off made the whole correction an
exact identity, and no membership or span check could see it). -/
def ventCorrectAtOn (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) : Circ :=
  Circ.expand envD 1
    (Circ.call "ventCorrectAt" [mBaseE, strideE, widthE, tgtBaseE, tgtStrideE])

theorem ventCorrectAtOn_shape (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) :
    ventCorrectAtOn mBaseE strideE widthE tgtBaseE tgtStrideE =
      Circ.forRange "b" (GExpr.lit 0) widthE
        (Circ.cif (GExpr.add mBaseE (GExpr.mul strideE (GExpr.var "b")))
          (Circ.Z (GExpr.add tgtBaseE (GExpr.mul tgtStrideE (GExpr.var "b"))))) := rfl

theorem ventCorrectAtOn_dSafe (dim off MB MS WD TB TS : Nat)
    (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hmb : mBaseE.eval env aenv = MB) (hms : strideE.eval env aenv = MS)
    (hwd : widthE.eval env aenv = WD) (htb : tgtBaseE.eval env aenv = TB)
    (hts : tgtStrideE.eval env aenv = TS)
    (hmbb : AvoidsVar mBaseE "b") (hmsb : AvoidsVar strideE "b")
    (htbb : AvoidsVar tgtBaseE "b") (htsb : AvoidsVar tgtStrideE "b")
    (hd : 0 < dim)
    (hband : ∀ b, b < WD → off + (MB + MS * b) < dim ∧ off + (TB + TS * b) < dim) :
    dSafe dim off (ventCorrectAtOn mBaseE strideE widthE tgtBaseE tgtStrideE) env aenv := by
  rw [ventCorrectAtOn_shape]
  have hMB : ∀ v : Nat, mBaseE.eval (("b", v) :: env) aenv = MB := by
    intro v; rw [eval_cons_of_avoids mBaseE hmbb env aenv v, hmb]
  have hMS : ∀ v : Nat, strideE.eval (("b", v) :: env) aenv = MS := by
    intro v; rw [eval_cons_of_avoids strideE hmsb env aenv v, hms]
  have hTB : ∀ v : Nat, tgtBaseE.eval (("b", v) :: env) aenv = TB := by
    intro v; rw [eval_cons_of_avoids tgtBaseE htbb env aenv v, htb]
  have hTS : ∀ v : Nat, tgtStrideE.eval (("b", v) :: env) aenv = TS := by
    intro v; rw [eval_cons_of_avoids tgtStrideE htsb env aenv v, hts]
  refine dSafe_forRange_of hd (fun b hb => ?_)
  have hbW : b < WD := by
    have h0 : b < GExpr.eval env aenv widthE - GExpr.eval env aenv (GExpr.lit 0) := hb
    simp only [GExpr.eval, hwd] at h0
    omega
  obtain ⟨h1, h2⟩ := hband b hbW
  -- ⚠ FULL `simp`, not `simp only [GExpr.eval]`: the latter leaves the variable LOOKUP opaque, so
  -- `omega` sees a different atom than the band hypothesis mentions.
  have hg : (GExpr.add mBaseE (GExpr.mul strideE (GExpr.var "b"))).eval
      (("b", GExpr.eval env aenv (GExpr.lit 0) + b) :: env) aenv = MB + MS * b := by
    simp [GExpr.eval, hMB, hMS]
  have ht : (GExpr.add tgtBaseE (GExpr.mul tgtStrideE (GExpr.var "b"))).eval
      (("b", GExpr.eval env aenv (GExpr.lit 0) + b) :: env) aenv = TB + TS * b := by
    simp [GExpr.eval, hTB, hTS]
  refine ⟨?_, ?_⟩
  · rw [hg]; exact h1
  -- ⚠ `Circ.Z q` is a DEF for `Circ.Rz q 0`; `rw [dSafe_Rz_iff]` cannot see through it, so state
  -- the unfolded form and let defeq do the work.
  · show dSafe dim off
      (Circ.Rz (GExpr.add tgtBaseE (GExpr.mul tgtStrideE (GExpr.var "b"))) (GExpr.lit 0))
      (("b", GExpr.eval env aenv (GExpr.lit 0) + b) :: env) aenv
    rw [dSafe_Rz_iff, ht]
    exact h2

theorem ventCorrectAtOn_dFrag (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) :
    dFrag (ventCorrectAtOn mBaseE strideE widthE tgtBaseE tgtStrideE) = true := by
  rw [ventCorrectAtOn_shape, dFrag_forRange_iff, dFrag_cif_iff]
  exact dFrag_Rz _ _

/-! ## §16. ★★★★★ THE L3 LOOP LAYER — `gLoop3`

Unlike `gLoop4`, this one is not a bare loop.  Its frozen body (`Gidney2025Direct.lean:913`) is a
THREE-limb prologue (the startup `lookup3c`), a DOUBLY NESTED `forRange`, and a one-limb epilogue:

    cxCascade ⨾ lookupPP ⨾ cxCascade
    ⨾ forRange "j" 2 W3a (forRange "k" 0 W3b (gLoop3Step ⨾ accYSwapG ⨾ mxDescending))
    ⨾ mzDescending

★ Two binders ⇒ value transport needs `eval_cons2_of_avoids`, and BOTH loop indices reach the step,
so `gLoop3StepOn_dSafe`'s two cascade bands become `∀ kj < W3A − 2, ∀ ki < W3B, …` with the outer
index shifted by the loop's own `lo = 2`.
★ Fuel 7, same as `gLoop4`: the deepest call is `gLoop3Step` (6), introduced on pass 1. -/

def gLoop3On (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE : GExpr) : Circ :=
  Circ.expand envD 7
    (Circ.call "gLoop3"
      [w3E, aE, bE, ellE, modE, dlogE, resE, addrE, ppE, helpE, tOffE, cbE])

/-- ★★★★★ **THE FACTORS EQUATION FOR `gLoop3`** — by `rfl`.  Every limb on the right is a gadget
this file has already closed ∀-layout; nothing here is transcribed. -/
theorem gLoop3_factors (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE : GExpr) :
    gLoop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE =
      Circ.seq
        (cxCascadeOn (GExpr.mul (GExpr.lit 2) w3E) (GExpr.lit 3) (valAtE dlogE (GExpr.lit 0))
          (GExpr.lit 1) addrE)
        (Circ.seq
          (Circ.expand envD 2
            (Circ.call "lookupPP"
              [GExpr.mul (GExpr.lit 2) w3E, GExpr.add ellE (GExpr.lit 1), addrE, ppE,
               GExpr.add resE (GExpr.lit 1), GExpr.lit 3, tOffE]))
          (Circ.seq
            (cxCascadeOn (GExpr.mul (GExpr.lit 2) w3E) (GExpr.lit 3) (valAtE dlogE (GExpr.lit 0))
              (GExpr.lit 1) addrE)
            (Circ.seq
              -- ★ THE SWAP AND THE RELEASE ARE ONCE PER ROUND `j`, NOT PER STEP `k` — they sit
              -- OUTSIDE the inner loop.  `rfl` is what established that; my first transcription
              -- put them inside and the anchor refused it.
              (Circ.forRange "j" (GExpr.lit 2) aE
                (Circ.seq
                  (Circ.forRange "k" (GExpr.lit 0) bE
                    (gLoop3StepOn w3E ellE modE dlogE resE addrE ppE helpE
                      (GExpr.var "j") (GExpr.var "k")
                      (GExpr.add
                        (GExpr.add tOffE
                          (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) w3E)))
                        (GExpr.mul
                          (GExpr.add (GExpr.mul (GExpr.var "j") bE) (GExpr.var "k"))
                          (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) w3E))))
                      cbE))
                  (Circ.seq
                    (accYSwapGOn (GExpr.add ellE (GExpr.lit 1))
                      (GExpr.add resE (GExpr.lit 1)) (GExpr.lit 3)
                      (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3))
                    (mxSweepOn (GExpr.add ellE (GExpr.lit 1))
                      (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3)))))
              (mzSweepOn (GExpr.add ellE (GExpr.lit 1)) (GExpr.add helpE (GExpr.lit 1))
                (GExpr.lit 3) cbE)))) := rfl

theorem gLoop3On_dFrag (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE : GExpr) :
    dFrag (gLoop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE) = true := by
  rw [gLoop3_factors]
  refine dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
    (dFrag_seq_of rfl rfl rfl (lookupOn_dFrag _ _ _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
        (dFrag_seq_of rfl rfl rfl ?_ (mzSweepOn_dFrag _ _ _ _))))
  rw [dFrag_forRange_iff]
  refine dFrag_seq_of rfl rfl rfl ?_
    (dFrag_seq_of rfl rfl rfl (accYSwapGOn_dFrag _ _ _ _ _) (mxSweepOn_dFrag _ _ _))
  rw [dFrag_forRange_iff]
  exact gLoop3StepOn_dFrag _ _ _ _ _ _ _ _ _ _ _ _

/-- ★★★★★ **`gLoop3`'s WIRE CONDITIONS, ∀ LAYOUT.**

Two binders and five limbs.  The bands that mention a loop index become bounded `∀`s — `hcas1` over
the OUTER round `2 ≤ jj < A3` (the loop's own `lo = 2`, so rounds 0 and 1 are never claimed) and
`hcas2` over the INNER step `kk < B3`.  Everything else is index-independent and carries over. -/
theorem gLoop3On_dSafe
    (dim off W3 A3 B3 L DL RS AD PP HP : Nat)
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hw3 : w3E.eval env aenv = W3) (ha : aE.eval env aenv = A3) (hb : bE.eval env aenv = B3)
    (hell : ellE.eval env aenv = L) (hdlog : dlogE.eval env aenv = DL)
    (hres : resE.eval env aenv = RS) (hadr : addrE.eval env aenv = AD)
    (hpp : ppE.eval env aenv = PP) (hhelp : helpE.eval env aenv = HP)
    -- ⚠ non-capture w.r.t. the TWO loop binders
    (hw3Lj : AvoidsVar w3E "j") (hellLj : AvoidsVar ellE "j") (hdlogLj : AvoidsVar dlogE "j")
    (hresLj : AvoidsVar resE "j") (hadrLj : AvoidsVar addrE "j") (hppLj : AvoidsVar ppE "j")
    (hhelpLj : AvoidsVar helpE "j") (hbLj : AvoidsVar bE "j")
    (hdlogLk : AvoidsVar dlogE "k") (hresLk : AvoidsVar resE "k")
    (hadrLk : AvoidsVar addrE "k") (hppLk : AvoidsVar ppE "k")
    -- the step's own non-capture list
    (hw3i : AvoidsVar w3E "i") (hw3S : AvoidsVar w3E "S") (hw3k : AvoidsVar w3E "k")
    (helli : AvoidsVar ellE "b") (hellk : AvoidsVar ellE "k") (hellS : AvoidsVar ellE "S")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppjO : AvoidsVar ppE "jOut")
    (hhelpS : AvoidsVar helpE "S") (hhelpjO : AvoidsVar helpE "jOut")
    (hhelpk : AvoidsVar helpE "k") (hhelpi : AvoidsVar helpE "i")
    (hdlogi : AvoidsVar dlogE "i") (hresi : AvoidsVar resE "i")
    (hresS : AvoidsVar resE "S") (hresjO : AvoidsVar resE "jOut")
    -- bands
    (hd : 0 < dim) (hW3 : 0 < 2 * W3)
    (hppcap : off + PP + 2 ^ (2 * W3) ≤ dim) (hadcap : off + AD + 2 * W3 ≤ dim)
    (hdisj : PP + 2 ^ (2 * W3) ≤ AD ∨ AD + 2 * W3 ≤ PP)
    (hres1 : ∀ jj, jj < L + 1 → off + (RS + 1 + 3 * jj) < dim)
    (hsepR : ∀ S jj, S < 2 ^ (2 * W3) → jj < L + 1 → PP + S ≠ RS + 1 + 3 * jj)
    (hout : ∀ jj, jj < L + 1 → off + (HP + 3 * jj) < dim)
    (hsep : ∀ S jj, S < 2 ^ (2 * W3) → jj < L + 1 → PP + S ≠ HP + 3 * jj)
    (hhelpband : ∀ i, i ≤ L + 1 → off + HP + (3 * i + 2) < dim)
    (hresHelp : RS ≠ HP)
    (hpro : ∀ i, i < 2 * W3 → off + (DL + 1 + 3 * i) < dim ∧ off + (AD + 1 * i) < dim
              ∧ DL + 1 + 3 * i ≠ AD + 1 * i)
    (hcas1 : ∀ jj, 2 ≤ jj → jj < A3 → ∀ i, i < W3 →
      off + (DL + (3 * (jj * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + W3 + 1 * i) < dim
      ∧ DL + (3 * (jj * W3) + 1) + 3 * i ≠ AD + W3 + 1 * i)
    (hcas2 : ∀ kk, kk < B3 → ∀ i, i < W3 →
      off + (RS + (3 * (kk * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ RS + (3 * (kk * W3) + 1) + 3 * i ≠ AD + 1 * i) :
    dSafe dim off (gLoop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE)
      env aenv := by
  rw [gLoop3_factors]
  -- derived non-capture facts for the composite arguments
  have hL1S : AvoidsVar (GExpr.add ellE (GExpr.lit 1)) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using hellS
  have hL1k : AvoidsVar (GExpr.add ellE (GExpr.lit 1)) "k" := by
    simpa [AvoidsVar, GExpr.freeVars] using hellk
  have hR1S : AvoidsVar (GExpr.add resE (GExpr.lit 1)) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using hresS
  have hR1j : AvoidsVar (GExpr.add resE (GExpr.lit 1)) "jOut" := by
    simpa [AvoidsVar, GExpr.freeVars] using hresjO
  have hR1i : AvoidsVar (GExpr.add resE (GExpr.lit 1)) "i" := by
    simpa [AvoidsVar, GExpr.freeVars] using hresi
  have hH1k : AvoidsVar (GExpr.add helpE (GExpr.lit 1)) "k" := by
    simpa [AvoidsVar, GExpr.freeVars] using hhelpk
  have hH1i : AvoidsVar (GExpr.add helpE (GExpr.lit 1)) "i" := by
    simpa [AvoidsVar, GExpr.freeVars] using hhelpi
  -- the two identical prologue cascades
  have hcx : dSafe dim off
      (cxCascadeOn (GExpr.mul (GExpr.lit 2) w3E) (GExpr.lit 3) (valAtE dlogE (GExpr.lit 0))
        (GExpr.lit 1) addrE) env aenv :=
    cxCascadeOn_dSafe dim off (2 * W3) 3 (DL + 1) 1 AD
      (GExpr.mul (GExpr.lit 2) w3E) (GExpr.lit 3) (valAtE dlogE (GExpr.lit 0)) (GExpr.lit 1)
      addrE env aenv (by simp [GExpr.eval, hw3]) rfl (by simp [valAtE, GExpr.eval, hdlog]) rfl
      hadr (by simp [AvoidsVar, GExpr.freeVars])
      (by simpa [AvoidsVar, GExpr.freeVars, valAtE] using hdlogi)
      (by simp [AvoidsVar, GExpr.freeVars]) hadri hd hpro
  refine dSafe_seq_of rfl rfl rfl hcx (dSafe_seq_of rfl rfl rfl ?_
    (dSafe_seq_of rfl rfl rfl hcx (dSafe_seq_of rfl rfl rfl ?_ ?_)))
  · -- the startup `lookup3c`, writing `Q_result`'s VALUE wires at `resBase + 1`
    exact lookupOn_dSafe dim off (2 * W3) (L + 1) AD PP (RS + 1) 3
      (GExpr.mul (GExpr.lit 2) w3E) (GExpr.add ellE (GExpr.lit 1)) addrE ppE
      (GExpr.add resE (GExpr.lit 1)) (GExpr.lit 3) tOffE env aenv
      (by simp [GExpr.eval, hw3]) (by simp [GExpr.eval, hell]) hadr hpp
      (by simp [GExpr.eval, hres]) rfl
      hadri hadrS hppi hppS hppjO hL1S hR1S hR1j
      (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
      hd hW3 hppcap hadcap hdisj hres1 hsepR
  · -- ★ THE NESTED LOOP
    refine dSafe_forRange_of hd (fun kj hkj => ?_)
    have hjb : 2 + kj < A3 := by
      have h0 : kj < GExpr.eval env aenv aE - GExpr.eval env aenv (GExpr.lit 2) := hkj
      simp only [GExpr.eval, ha] at h0
      omega
    -- values under the OUTER binder
    have e1ell : ellE.eval (("j", (2 : Nat) + kj) :: env) aenv = L := by
      rw [eval_cons_of_avoids ellE hellLj env aenv ((2 : Nat) + kj), hell]
    have e1res : resE.eval (("j", (2 : Nat) + kj) :: env) aenv = RS := by
      rw [eval_cons_of_avoids resE hresLj env aenv ((2 : Nat) + kj), hres]
    have e1help : helpE.eval (("j", (2 : Nat) + kj) :: env) aenv = HP := by
      rw [eval_cons_of_avoids helpE hhelpLj env aenv ((2 : Nat) + kj), hhelp]
    have e1b : bE.eval (("j", (2 : Nat) + kj) :: env) aenv = B3 := by
      rw [eval_cons_of_avoids bE hbLj env aenv ((2 : Nat) + kj), hb]
    refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ ?_)
    · -- the INNER loop over `k`
      refine dSafe_forRange_of hd (fun ki hki => ?_)
      have hkb : ki < B3 := by
        have h0 : ki < GExpr.eval (("j", (2 : Nat) + kj) :: env) aenv bE
            - GExpr.eval (("j", (2 : Nat) + kj) :: env) aenv (GExpr.lit 0) := hki
        simp only [GExpr.eval, e1b] at h0
        omega
      have ejv : (GExpr.var "j").eval
          (("k", (0 : Nat) + ki) :: ("j", (2 : Nat) + kj) :: env) aenv = 2 + kj := by
        simp [GExpr.eval]
      have ekv : (GExpr.var "k").eval
          (("k", (0 : Nat) + ki) :: ("j", (2 : Nat) + kj) :: env) aenv = ki := by
        simp [GExpr.eval]
      exact gLoop3StepOn_dSafe dim off W3 L AD PP HP w3E ellE modE dlogE resE addrE ppE helpE
        (GExpr.var "j") (GExpr.var "k")
        (GExpr.add (GExpr.add tOffE (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) w3E)))
          (GExpr.mul (GExpr.add (GExpr.mul (GExpr.var "j") bE) (GExpr.var "k"))
            (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) w3E)))) cbE
        (("k", (0 : Nat) + ki) :: ("j", (2 : Nat) + kj) :: env) aenv
        (by rw [eval_cons2_of_avoids w3E hw3Lj hw3k env aenv _ _, hw3])
        (by rw [eval_cons2_of_avoids ellE hellLj hellk env aenv _ _, hell])
        (by rw [eval_cons2_of_avoids addrE hadrLj hadrLk env aenv _ _, hadr])
        (by rw [eval_cons2_of_avoids ppE hppLj hppLk env aenv _ _, hpp])
        (by rw [eval_cons2_of_avoids helpE hhelpLj hhelpk env aenv _ _, hhelp])
        hw3i hw3S hw3k helli hellk hellS hadri hadrS hppi hppS hppjO hhelpS hhelpjO hhelpk
        hd hW3 hppcap hadcap hdisj hout hsep hhelpband
        (fun i hi => by
          rw [eval_cons2_of_avoids dlogE hdlogLj hdlogLk env aenv _ _, hdlog, ejv]
          exact hcas1 (2 + kj) (by omega) hjb i hi)
        (fun i hi => by
          rw [eval_cons2_of_avoids resE hresLj hresLk env aenv _ _, hres, ekv]
          exact hcas2 ki hkb i hi)
        (by simpa [AvoidsVar, GExpr.freeVars, valAtE] using ⟨hdlogi, hw3i⟩)
        (by simpa [AvoidsVar, GExpr.freeVars, valAtE] using ⟨hresi, hw3i⟩)
    · -- the once-per-round SWAP
      exact accYSwapGOn_dSafe dim off (L + 1) (RS + 1) 3 (HP + 1) 3
        (GExpr.add ellE (GExpr.lit 1)) (GExpr.add resE (GExpr.lit 1)) (GExpr.lit 3)
        (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3) _ aenv
        (by simp [GExpr.eval, e1ell]) (by simp [GExpr.eval, e1res]) rfl
        (by simp [GExpr.eval, e1help]) rfl
        hR1i (by simp [AvoidsVar, GExpr.freeVars]) hH1i (by simp [AvoidsVar, GExpr.freeVars])
        hd (fun i hi => ⟨hres1 i hi, by have := hhelpband i (by omega); omega, by omega⟩)
    · -- the once-per-round X-BASIS release of the swapped-out helper
      exact mxSweepOn_dSafe dim off (L + 1) (HP + 1) 3
        (GExpr.add ellE (GExpr.lit 1)) (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3) _ aenv
        (by simp [GExpr.eval, e1ell]) (by simp [GExpr.eval, e1help]) rfl
        hL1k hH1k (by simp [AvoidsVar, GExpr.freeVars]) hd
        (fun m hm => by have := hhelpband m (by omega); omega)
  · -- the Z-BASIS deallocation of the helper, asserted zero
    exact mzSweepOn_dSafe dim off (L + 1) (HP + 1) 3
      (GExpr.add ellE (GExpr.lit 1)) (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3) cbE env aenv
      (by simp [GExpr.eval, hell]) (by simp [GExpr.eval, hhelp]) rfl
      hL1k hH1k (by simp [AvoidsVar, GExpr.freeVars]) hd
      (fun m hm => by have := hhelpband m (by omega); omega)

/-- ★★★★★ **`gLoop3`'s DENSITY CHANNEL, ∀ LAYOUT.** -/
theorem gLoop3On_channel (dim off : Nat) (hd : 0 < dim)
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gLoop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE) env aenv) :
    ∃ C : BaseCom dim,
      (gLoop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE).toBaseCom
          aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gLoop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE) env f) :=
  dFrag_channel_dSem dim hd _ (gLoop3On_dFrag _ _ _ _ _ _ _ _ _ _ _ _) aenv env off hsafe

/-! ## §17. ★★★★★ THE L3 UNLOOP LAYER — `gUnloop3`

The largest of the three.  Its frozen body (`Gidney2025Direct.lean:1073`) DESCENDS, runs TWO passes
per round, and has a five-limb epilogue:

    forRangeDown "t" (W3a − 2)
      ( forRangeDown "k" W3b (gUnloop3Step …pass 1…)      -- lookup3b, fresh vent
        ⨾ ventCorrectAt ⨾ accYSwapG
        ⨾ forRangeDown "k" W3b (gUnloop3Step …pass 2…) )  -- lookup3a, pops loop3's vent
    ⨾ mzDescending ⨾ mxDescending ⨾ cxCascade ⨾ ventPhaseup ⨾ cxCascade

★ `forRangeDown v hi` binds `v ↦ k` with `k < hi` and NO `lo` offset — unlike `forRange`.  The
program therefore re-indexes: `t` runs `W3a−3 … 0` and the round is `j = t + 2`, so rounds 0 and 1
are never visited.  ⚠ Iterating `t` to a bare `0` without the `+2` would run rounds `loop3` never
ran; the frozen file's own comment says so at `:1078-1079`, and the `+2` is visible in the `factors`
equation below.
★ ⚠ THE DESCENDING ORDER IS INVISIBLE TO `dSafe`: the obligation is over the same index SET either
way.  This layer therefore does NOT certify that the uncomputation runs in the reverse order of the
computation — only that every wire it touches is in range. -/

def gUnloop3On (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE : GExpr) :
    Circ :=
  Circ.expand envD 7
    (Circ.call "gUnloop3"
      [w3E, aE, bE, ellE, modE, dlogE, resE, addrE, ppE, helpE, tOffE, ventCE, ventAE, cbE])

/-- ★★★★★ **THE FACTORS EQUATION FOR `gUnloop3`** — by `rfl`. -/
theorem gUnloop3_factors
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE : GExpr) :
    gUnloop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE =
      Circ.seq
        (Circ.forRangeDown "t" (GExpr.sub aE (GExpr.lit 2))
          (Circ.seq
            (Circ.forRangeDown "k" bE
              (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE
                (GExpr.add (GExpr.var "t") (GExpr.lit 2)) (GExpr.var "k")
                (GExpr.add tOffE
                  (GExpr.mul
                    (GExpr.mul (GExpr.lit 2)
                      (GExpr.add
                        (GExpr.mul (GExpr.add (GExpr.var "t") (GExpr.lit 2))
                          (GExpr.mul (GExpr.lit 2) bE))
                        (GExpr.var "k")))
                    (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) w3E))))
                (GExpr.add tOffE
                  (GExpr.mul
                    (GExpr.mul (GExpr.lit 2)
                      (GExpr.add
                        (GExpr.mul (GExpr.add (GExpr.var "t") (GExpr.lit 2))
                          (GExpr.mul (GExpr.lit 2) bE))
                        (GExpr.var "k")))
                    (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) w3E))))
                cbE))
            (Circ.seq
              (ventCorrectAtOn (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3)
                (GExpr.add ellE (GExpr.lit 1)) (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3))
              (Circ.seq
                (accYSwapGOn (GExpr.add ellE (GExpr.lit 1)) (GExpr.add resE (GExpr.lit 1))
                  (GExpr.lit 3) (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3))
                (Circ.forRangeDown "k" bE
                  (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE
                    (GExpr.add (GExpr.var "t") (GExpr.lit 2)) (GExpr.var "k")
                    (GExpr.add tOffE
                      (GExpr.mul
                        (GExpr.mul (GExpr.lit 2)
                          (GExpr.add
                            (GExpr.add
                              (GExpr.mul (GExpr.add (GExpr.var "t") (GExpr.lit 2))
                                (GExpr.mul (GExpr.lit 2) bE))
                              bE)
                            (GExpr.var "k")))
                        (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) w3E))))
                    (GExpr.add
                      (GExpr.add ventAE
                        (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) w3E)))
                      (GExpr.mul
                        (GExpr.add
                          (GExpr.mul (GExpr.add (GExpr.var "t") (GExpr.lit 2)) bE)
                          (GExpr.var "k"))
                        (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) w3E))))
                    cbE))))))
        (Circ.seq
          (mzSweepOn (GExpr.add ellE (GExpr.lit 1)) (GExpr.add helpE (GExpr.lit 1))
            (GExpr.lit 3) cbE)
          (Circ.seq
            (mxSweepOn (GExpr.add ellE (GExpr.lit 1)) (GExpr.add resE (GExpr.lit 1))
              (GExpr.lit 3))
            (Circ.seq
              (cxCascadeOn (GExpr.mul (GExpr.lit 2) w3E) (GExpr.lit 3)
                (valAtE dlogE (GExpr.lit 0)) (GExpr.lit 1) addrE)
              (Circ.seq
                (ventOn (GExpr.mul (GExpr.lit 2) w3E) (GExpr.add ellE (GExpr.lit 1)) addrE ppE
                  (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E))
                  (GExpr.mul ventCE (GExpr.lit 4096)) (GExpr.add resE (GExpr.lit 1))
                  (GExpr.lit 3))
                (cxCascadeOn (GExpr.mul (GExpr.lit 2) w3E) (GExpr.lit 3)
                  (valAtE dlogE (GExpr.lit 0)) (GExpr.lit 1) addrE))))) := rfl

theorem gUnloop3On_dFrag
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE : GExpr) :
    dFrag (gUnloop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE)
      = true := by
  rw [gUnloop3_factors]
  refine dFrag_seq_of rfl rfl rfl ?_
    (dFrag_seq_of rfl rfl rfl (mzSweepOn_dFrag _ _ _ _)
      (dFrag_seq_of rfl rfl rfl (mxSweepOn_dFrag _ _ _)
        (dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
          (dFrag_seq_of rfl rfl rfl (ventOn_dFrag _ _ _ _ _ _ _ _)
            (cxCascadeOn_dFrag _ _ _ _ _)))))
  rw [dFrag_forRangeDown_iff]
  refine dFrag_seq_of rfl rfl rfl ?_
    (dFrag_seq_of rfl rfl rfl (ventCorrectAtOn_dFrag _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl (accYSwapGOn_dFrag _ _ _ _ _) ?_))
  · rw [dFrag_forRangeDown_iff]; exact gUnloop3StepOn_dFrag _ _ _ _ _ _ _ _ _ _ _ _ _
  · rw [dFrag_forRangeDown_iff]; exact gUnloop3StepOn_dFrag _ _ _ _ _ _ _ _ _ _ _ _ _

/-- ★★★★★ **`gUnloop3`'s WIRE CONDITIONS, ∀ LAYOUT.**

Nine limbs across two nesting levels.  `hcas1` is bounded by `2 ≤ jj < A3` — the re-indexed round,
NOT `t` — which is what records that the `+2` in `forRangeDown "t" (W3a − 2)` is load-bearing. -/
theorem gUnloop3On_dSafe
    (dim off W3 A3 B3 L DL RS AD PP HP : Nat)
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hw3 : w3E.eval env aenv = W3) (ha : aE.eval env aenv = A3) (hb : bE.eval env aenv = B3)
    (hell : ellE.eval env aenv = L) (hdlog : dlogE.eval env aenv = DL)
    (hres : resE.eval env aenv = RS) (hadr : addrE.eval env aenv = AD)
    (hpp : ppE.eval env aenv = PP) (hhelp : helpE.eval env aenv = HP)
    -- ⚠ non-capture w.r.t. the loop binders `"t"` and `"k"`
    (hw3Lt : AvoidsVar w3E "t") (hellLt : AvoidsVar ellE "t") (hdlogLt : AvoidsVar dlogE "t")
    (hresLt : AvoidsVar resE "t") (hadrLt : AvoidsVar addrE "t") (hppLt : AvoidsVar ppE "t")
    (hhelpLt : AvoidsVar helpE "t") (hbLt : AvoidsVar bE "t")
    (hw3Lk : AvoidsVar w3E "k") (hdlogLk : AvoidsVar dlogE "k") (hresLk : AvoidsVar resE "k")
    (hadrLk : AvoidsVar addrE "k") (hppLk : AvoidsVar ppE "k")
    -- the step's own non-capture list
    (hw3b : AvoidsVar w3E "b") (hw3i : AvoidsVar w3E "i") (hw3S : AvoidsVar w3E "S")
    (hw3mL : AvoidsVar w3E "mL") (hw3mH : AvoidsVar w3E "mH")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppjO : AvoidsVar ppE "jOut")
    (hppb : AvoidsVar ppE "b") (hppmL : AvoidsVar ppE "mL") (hppmH : AvoidsVar ppE "mH")
    (hellS : AvoidsVar ellE "S") (hellk : AvoidsVar ellE "k") (hellb : AvoidsVar ellE "b")
    (hhS : AvoidsVar helpE "S") (hhj : AvoidsVar helpE "jOut") (hhk : AvoidsVar helpE "k")
    (hhb : AvoidsVar helpE "b") (hhelpi : AvoidsVar helpE "i")
    (hdlogi : AvoidsVar dlogE "i") (hresi : AvoidsVar resE "i") (hresb : AvoidsVar resE "b")
    -- bands
    (hd : 0 < dim) (hW3 : 0 < W3) (hL : 1 ≤ L)
    (hppcap : off + PP + 2 ^ (2 * W3) ≤ dim) (hadcap : off + AD + 2 * W3 ≤ dim)
    (hdisj : PP + 2 ^ (2 * W3) ≤ AD ∨ AD + 2 * W3 ≤ PP)
    (hout : ∀ jj, jj < L + 1 → off + (HP + 3 * jj) < dim)
    (hsep : ∀ S jj, S < 2 ^ (2 * W3) → jj < L + 1 → PP + S ≠ HP + 3 * jj)
    (hhelpband : ∀ i, i ≤ L + 1 → off + HP + (3 * i + 2) < dim)
    (hcifg : off + (3 * (L + 1) + 2) < dim)
    (hres1 : ∀ jj, jj < L + 1 → off + (RS + 1 + 3 * jj) < dim)
    (hresHelp : RS ≠ HP)
    (hpro : ∀ i, i < 2 * W3 → off + (DL + 1 + 3 * i) < dim ∧ off + (AD + 1 * i) < dim
              ∧ DL + 1 + 3 * i ≠ AD + 1 * i)
    (hcas1 : ∀ jj, 2 ≤ jj → jj < A3 → ∀ i, i < W3 →
      off + (DL + (3 * (jj * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + W3 + 1 * i) < dim
      ∧ DL + (3 * (jj * W3) + 1) + 3 * i ≠ AD + W3 + 1 * i)
    (hcas2 : ∀ kk, kk < B3 → ∀ i, i < W3 →
      off + (RS + (3 * (kk * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ RS + (3 * (kk * W3) + 1) + 3 * i ≠ AD + 1 * i)
    (hvplcap : off + PP + 2 ^ W3 ≤ dim)
    (hvphcap : off + (PP + 2 ^ W3) + 2 ^ W3 ≤ dim)
    (hvadrlo : off + AD + W3 ≤ dim) (hvadrhi : off + (AD + W3) + W3 ≤ dim)
    (hvdlo : PP + 2 ^ W3 ≤ AD ∨ AD + W3 ≤ PP)
    (hvdhi : (PP + 2 ^ W3) + 2 ^ W3 ≤ AD + W3 ∨ (AD + W3) + W3 ≤ PP + 2 ^ W3)
    (hvflip : ∀ mL mH, mL < 2 ^ W3 → mH < 2 ^ W3 →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ W3) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ W3) + mH) :
    dSafe dim off
      (gUnloop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE)
      env aenv := by
  rw [gUnloop3_factors]
  have e1 : 2 * W3 / 2 = W3 := by omega
  have e2 : 2 * W3 - 2 * W3 / 2 = W3 := by omega
  -- derived non-capture facts
  have hL1S : AvoidsVar (GExpr.add ellE (GExpr.lit 1)) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using hellS
  have hL1k : AvoidsVar (GExpr.add ellE (GExpr.lit 1)) "k" := by
    simpa [AvoidsVar, GExpr.freeVars] using hellk
  have hR1i : AvoidsVar (GExpr.add resE (GExpr.lit 1)) "i" := by
    simpa [AvoidsVar, GExpr.freeVars] using hresi
  have hR1k : AvoidsVar (GExpr.add resE (GExpr.lit 1)) "k" := by
    simpa [AvoidsVar, GExpr.freeVars] using hresLk
  have hR1b : AvoidsVar (GExpr.add resE (GExpr.lit 1)) "b" := by
    simpa [AvoidsVar, GExpr.freeVars] using hresb
  have hH1k : AvoidsVar (GExpr.add helpE (GExpr.lit 1)) "k" := by
    simpa [AvoidsVar, GExpr.freeVars] using hhk
  have hH1i : AvoidsVar (GExpr.add helpE (GExpr.lit 1)) "i" := by
    simpa [AvoidsVar, GExpr.freeVars] using hhelpi
  have hH1b : AvoidsVar (GExpr.add helpE (GExpr.lit 1)) "b" := by
    simpa [AvoidsVar, GExpr.freeVars] using hhb
  have hphi : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "i" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppi, hw3i⟩
  have hphS : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "S" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppS, hw3S⟩
  have hphb : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "b" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppb, hw3b⟩
  have hphL : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "mL" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppmL, hw3mL⟩
  have hphH : AvoidsVar (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E)) "mH" := by
    simpa [AvoidsVar, GExpr.freeVars] using ⟨hppmH, hw3mH⟩
  have hcx : dSafe dim off
      (cxCascadeOn (GExpr.mul (GExpr.lit 2) w3E) (GExpr.lit 3) (valAtE dlogE (GExpr.lit 0))
        (GExpr.lit 1) addrE) env aenv :=
    cxCascadeOn_dSafe dim off (2 * W3) 3 (DL + 1) 1 AD
      (GExpr.mul (GExpr.lit 2) w3E) (GExpr.lit 3) (valAtE dlogE (GExpr.lit 0)) (GExpr.lit 1)
      addrE env aenv (by simp [GExpr.eval, hw3]) rfl (by simp [valAtE, GExpr.eval, hdlog]) rfl
      hadr (by simp [AvoidsVar, GExpr.freeVars])
      (by simpa [AvoidsVar, GExpr.freeVars, valAtE] using hdlogi)
      (by simp [AvoidsVar, GExpr.freeVars]) hadri hd hpro
  refine dSafe_seq_of rfl rfl rfl ?_
    (dSafe_seq_of rfl rfl rfl ?_
      (dSafe_seq_of rfl rfl rfl ?_
        (dSafe_seq_of rfl rfl rfl hcx (dSafe_seq_of rfl rfl rfl ?_ hcx))))
  · -- ★ THE DESCENDING ROUND LOOP
    refine dSafe_forRangeDown_of hd (fun kt hkt => ?_)
    have htb : kt + 2 < A3 := by
      have h0 : kt < GExpr.eval env aenv (GExpr.sub aE (GExpr.lit 2)) := hkt
      simp only [GExpr.eval, ha] at h0
      omega
    have e1ell : ellE.eval (("t", kt) :: env) aenv = L := by
      rw [eval_cons_of_avoids ellE hellLt env aenv kt, hell]
    have e1res : resE.eval (("t", kt) :: env) aenv = RS := by
      rw [eval_cons_of_avoids resE hresLt env aenv kt, hres]
    have e1help : helpE.eval (("t", kt) :: env) aenv = HP := by
      rw [eval_cons_of_avoids helpE hhelpLt env aenv kt, hhelp]
    have e1b : bE.eval (("t", kt) :: env) aenv = B3 := by
      rw [eval_cons_of_avoids bE hbLt env aenv kt, hb]
    -- ★ BOTH PASSES ARE THE SAME OBLIGATION: only the table/vent offsets differ, and `dSafe`
    -- constrains neither.  So one `have` serves pass 1 and pass 2.
    have hpass : ∀ tE vE : GExpr,
        dSafe dim off
          (Circ.forRangeDown "k" bE
            (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE
              (GExpr.add (GExpr.var "t") (GExpr.lit 2)) (GExpr.var "k") tE vE cbE))
          (("t", kt) :: env) aenv := by
      intro tE vE
      refine dSafe_forRangeDown_of hd (fun ki hki => ?_)
      have hkb : ki < B3 := by
        have h0 : ki < GExpr.eval (("t", kt) :: env) aenv bE := hki
        simp only [e1b] at h0
        omega
      have ejv : (GExpr.add (GExpr.var "t") (GExpr.lit 2)).eval
          (("k", ki) :: ("t", kt) :: env) aenv = kt + 2 := by simp [GExpr.eval]
      have ekv : (GExpr.var "k").eval (("k", ki) :: ("t", kt) :: env) aenv = ki := by
        simp [GExpr.eval]
      exact gUnloop3StepOn_dSafe dim off W3 L AD PP HP w3E ellE modE dlogE resE addrE ppE helpE
        (GExpr.add (GExpr.var "t") (GExpr.lit 2)) (GExpr.var "k") tE vE cbE
        (("k", ki) :: ("t", kt) :: env) aenv
        (by rw [eval_cons2_of_avoids w3E hw3Lt hw3Lk env aenv _ _, hw3])
        (by rw [eval_cons2_of_avoids ellE hellLt hellk env aenv _ _, hell])
        (by rw [eval_cons2_of_avoids addrE hadrLt hadrLk env aenv _ _, hadr])
        (by rw [eval_cons2_of_avoids ppE hppLt hppLk env aenv _ _, hpp])
        (by rw [eval_cons2_of_avoids helpE hhelpLt hhk env aenv _ _, hhelp])
        hw3b hw3i hw3S hw3mL hw3mH hadri hadrS hppi hppS hppjO hppb hppmL hppmH
        hellS hellk hellb hhS hhj hhk hhb
        (by simpa [AvoidsVar, GExpr.freeVars, valAtE] using ⟨hdlogi, hw3i⟩)
        (by simpa [AvoidsVar, GExpr.freeVars, valAtE] using ⟨hresi, hw3i⟩)
        hd hW3 hL hppcap hadcap hdisj hout hsep hhelpband hcifg
        (fun i hi => by
          rw [eval_cons2_of_avoids dlogE hdlogLt hdlogLk env aenv _ _, hdlog, ejv]
          exact hcas1 (kt + 2) (by omega) htb i hi)
        (fun i hi => by
          rw [eval_cons2_of_avoids resE hresLt hresLk env aenv _ _, hres, ekv]
          exact hcas2 ki hkb i hi)
        hvplcap hvphcap hvadrlo hvadrhi hvdlo hvdhi hvflip
    refine dSafe_seq_of rfl rfl rfl (hpass _ _)
      (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ (hpass _ _)))
    · -- the deferred-phase correction loop3 pushed
      exact ventCorrectAtOn_dSafe dim off (HP + 1) 3 (L + 1) (HP + 1) 3
        (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3) (GExpr.add ellE (GExpr.lit 1))
        (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3) _ aenv
        (by simp [GExpr.eval, e1help]) rfl (by simp [GExpr.eval, e1ell])
        (by simp [GExpr.eval, e1help]) rfl
        hH1b (by simp [AvoidsVar, GExpr.freeVars]) hH1b (by simp [AvoidsVar, GExpr.freeVars])
        hd (fun b hbW => ⟨by have := hhelpband b (by omega); omega,
                          by have := hhelpband b (by omega); omega⟩)
    · -- the per-round swap
      exact accYSwapGOn_dSafe dim off (L + 1) (RS + 1) 3 (HP + 1) 3
        (GExpr.add ellE (GExpr.lit 1)) (GExpr.add resE (GExpr.lit 1)) (GExpr.lit 3)
        (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3) _ aenv
        (by simp [GExpr.eval, e1ell]) (by simp [GExpr.eval, e1res]) rfl
        (by simp [GExpr.eval, e1help]) rfl
        hR1i (by simp [AvoidsVar, GExpr.freeVars]) hH1i (by simp [AvoidsVar, GExpr.freeVars])
        hd (fun i hi => ⟨hres1 i hi, by have := hhelpband i (by omega); omega, by omega⟩)
  · -- epilogue: Z-basis deallocation of the helper
    exact mzSweepOn_dSafe dim off (L + 1) (HP + 1) 3
      (GExpr.add ellE (GExpr.lit 1)) (GExpr.add helpE (GExpr.lit 1)) (GExpr.lit 3) cbE env aenv
      (by simp [GExpr.eval, hell]) (by simp [GExpr.eval, hhelp]) rfl
      hL1k hH1k (by simp [AvoidsVar, GExpr.freeVars]) hd
      (fun m hm => by have := hhelpband m (by omega); omega)
  · -- epilogue: X-basis release of `Q_unresult`
    exact mxSweepOn_dSafe dim off (L + 1) (RS + 1) 3
      (GExpr.add ellE (GExpr.lit 1)) (GExpr.add resE (GExpr.lit 1)) (GExpr.lit 3) env aenv
      (by simp [GExpr.eval, hell]) (by simp [GExpr.eval, hres]) rfl
      hL1k hR1k (by simp [AvoidsVar, GExpr.freeVars]) hd
      (fun m hm => by have := hres1 m hm; omega)
  · -- epilogue: the startup vent's deferred phase, paid on `Q_dlog`'s address
    exact ventOn_dSafe dim off (2 * W3) (L + 1) AD PP (PP + 2 ^ W3) (RS + 1) 3
      (GExpr.mul (GExpr.lit 2) w3E) (GExpr.add ellE (GExpr.lit 1)) addrE ppE
      (GExpr.add ppE (GExpr.pow (GExpr.lit 2) w3E))
      (GExpr.mul ventCE (GExpr.lit 4096)) (GExpr.add resE (GExpr.lit 1)) (GExpr.lit 3) env aenv
      (by simp [GExpr.eval, hw3]) (by simp [GExpr.eval, hell]) hadr hpp
      (by simp [GExpr.eval, hpp, hw3]) (by simp [GExpr.eval, hres]) rfl
      (by simpa [AvoidsVar, GExpr.freeVars] using hw3b)
      (by simpa [AvoidsVar, GExpr.freeVars] using hw3i)
      (by simpa [AvoidsVar, GExpr.freeVars] using hw3S)
      (by simpa [AvoidsVar, GExpr.freeVars] using hw3mL)
      hadri hadrS hppi hppS hppb hppmL hppmH
      hphi hphS hphb hphL hphH hR1b (by simp [AvoidsVar, GExpr.freeVars])
      hd (by omega) (by omega)
      (by rw [e1]; exact hvplcap) (by rw [e2]; exact hvphcap)
      (by rw [e1]; exact hvadrlo) (by rw [e2, e1]; exact hvadrhi)
      (by rw [e1]; exact hvdlo) (by rw [e2, e1]; exact hvdhi)
      (fun b hbW => by have := hres1 b hbW; omega)
      (by rw [e2, e1]; exact hvflip)

/-- ★★★★★ **`gUnloop3`'s DENSITY CHANNEL, ∀ LAYOUT.** -/
theorem gUnloop3On_channel (dim off : Nat) (hd : 0 < dim)
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gUnloop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE)
      env aenv) :
    ∃ C : BaseCom dim,
      (gUnloop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE).toBaseCom
          aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gUnloop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE)
              env f) :=
  dFrag_channel_dSem dim hd _ (gUnloop3On_dFrag _ _ _ _ _ _ _ _ _ _ _ _ _ _) aenv env off hsafe

/-! ## §18. THE LOOP-2 COLUMN'S THREE MISSING LIMBS

Survey before deriving, again.  `gLoop2Step`/`gUnloop2Step` need `conditionalAddPNC` (✅ §9e's
`condAddPNCOn`) and `addConstMeasured`, which is NOT ∀-layout yet.  Unfolding it one level:

    addConstMeasured W d cb = loadConst ⨾ gidneyAddMeasured ⨾ loadConst
    gidneyAddMeasured n cb  = gidneyForward ⨾ finalCxCascade ⨾ gidneyMeasReverse

and `gidneyForwardOn` / `finalCxCascadeOn` / `gidneyMeasReverseOn` ALL already exist (§12).  So the
only genuinely new leaf is `loadConst`, which is `prepMaskedP` with an `X` where the `CX` is — the
same `forRange`+`ite` shape, one hypothesis lighter (no flag wire). -/

/-- `loadConst` — unconditional `X` on the read positions where `d` has a bit set.
⚠ `dSafe`'s `.ite` arm constrains only the branch TAKEN, so this is proved for BOTH branches via
`dSafe_ite_of`; the constant `d` is therefore irrelevant to the wire conditions, as it should be. -/
def loadConstOn (WE dE : GExpr) : Circ :=
  Circ.expand envD 1 (Circ.call "loadConst" [WE, dE])

theorem loadConstOn_shape (WE dE : GExpr) :
    loadConstOn WE dE =
      Circ.forRange "b" (GExpr.lit 0) WE
        (Circ.ite (GPred.testBit dE (GExpr.var "b"))
          (Circ.X (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip) := rfl

theorem loadConstOn_dSafe (dim off W : Nat) (WE dE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hWv : WE.eval env aenv = W) (hd : 0 < dim)
    (hband : ∀ b, b < W → off + 3 * b < dim) :
    dSafe dim off (loadConstOn WE dE) env aenv := by
  rw [loadConstOn_shape]
  refine dSafe_forRange_of hd (fun b hb => ?_)
  have hbW : b < W := by
    have h0 : b < GExpr.eval env aenv WE - GExpr.eval env aenv (GExpr.lit 0) := hb
    simp only [GExpr.eval, hWv] at h0
    omega
  have hb1 := hband b hbW
  refine dSafe_ite_of ?_ hd
  rw [dSafe_X_iff]
  (try simp [GExpr.eval]) <;> omega

theorem loadConstOn_dFrag (WE dE : GExpr) : dFrag (loadConstOn WE dE) = true := by
  rw [loadConstOn_shape, dFrag_forRange_iff]
  exact dFrag_ite_of _ (dFrag_X _) dFrag_skip

/-- `gidneyAddMeasured` — THE measured Gidney adder.  Three limbs, all already ∀-layout. -/
def gidneyAddMeasuredOn (nE cbE : GExpr) : Circ :=
  Circ.expand envD 4 (Circ.call "gidneyAddMeasured" [nE, cbE])

theorem gidneyAddMeasuredOn_shape (nE cbE : GExpr) :
    gidneyAddMeasuredOn nE cbE =
      Circ.seq (gidneyForwardOn nE)
        (Circ.seq (finalCxCascadeOn nE) (gidneyMeasReverseOn nE cbE)) := rfl

theorem gidneyAddMeasuredOn_dSafe (dim off N : Nat) (nE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hnk : AvoidsVar nE "k")
    (hd : 0 < dim) (hN : 2 ≤ N)
    (hband : ∀ i, i ≤ N → off + (3 * i + 2) < dim) :
    dSafe dim off (gidneyAddMeasuredOn nE cbE) env aenv := by
  rw [gidneyAddMeasuredOn_shape]
  refine dSafe_seq_of rfl rfl rfl (gidneyForwardOn_dSafe dim off N nE env aenv hnv hd hN hband)
    (dSafe_seq_of rfl rfl rfl ?_
      (gidneyMeasReverseOn_dSafe dim off N nE cbE env aenv hnv hnk hd hN hband))
  exact finalCxCascadeOn_dSafe dim off N nE env aenv hnv hd
    (fun i hi => by have := hband i (by omega); omega)

theorem gidneyAddMeasuredOn_dFrag (nE cbE : GExpr) :
    dFrag (gidneyAddMeasuredOn nE cbE) = true := by
  rw [gidneyAddMeasuredOn_shape]
  exact dFrag_seq_of rfl rfl rfl (gidneyForwardOn_dFrag _)
    (dFrag_seq_of rfl rfl rfl (finalCxCascadeOn_dFrag _) (gidneyMeasReverseOn_dFrag _ _))

/-- `addConstMeasured` — load the constant, run the measured adder, unload. -/
def addConstMeasuredOn (WE dE cbE : GExpr) : Circ :=
  Circ.expand envD 5 (Circ.call "addConstMeasured" [WE, dE, cbE])

theorem addConstMeasuredOn_shape (WE dE cbE : GExpr) :
    addConstMeasuredOn WE dE cbE =
      Circ.seq (loadConstOn WE dE)
        (Circ.seq (gidneyAddMeasuredOn WE cbE) (loadConstOn WE dE)) := rfl

theorem addConstMeasuredOn_dSafe (dim off W : Nat) (WE dE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hWv : WE.eval env aenv = W) (hWk : AvoidsVar WE "k")
    (hd : 0 < dim) (hW : 2 ≤ W)
    (hband : ∀ i, i ≤ W → off + (3 * i + 2) < dim) :
    dSafe dim off (addConstMeasuredOn WE dE cbE) env aenv := by
  rw [addConstMeasuredOn_shape]
  have hload : dSafe dim off (loadConstOn WE dE) env aenv :=
    loadConstOn_dSafe dim off W WE dE env aenv hWv hd
      (fun b hbW => by have := hband b (by omega); omega)
  exact dSafe_seq_of rfl rfl rfl hload
    (dSafe_seq_of rfl rfl rfl
      (gidneyAddMeasuredOn_dSafe dim off W WE cbE env aenv hWv hWk hd hW hband) hload)

theorem addConstMeasuredOn_dFrag (WE dE cbE : GExpr) :
    dFrag (addConstMeasuredOn WE dE cbE) = true := by
  rw [addConstMeasuredOn_shape]
  exact dFrag_seq_of rfl rfl rfl (loadConstOn_dFrag _ _)
    (dFrag_seq_of rfl rfl rfl (gidneyAddMeasuredOn_dFrag _ _) (loadConstOn_dFrag _ _))

/-! ## §19. ★★★★★ THE L1 LOOP LAYER — `gLoop1`

★ REUSE: this one needed NO new limb.  `gLoop1` (`Gidney2025Direct.lean:776`) is a single
`forRange` whose five-limb body is `cxCascade ⨾ lookupPP ⨾ embed dlogBase gidneyAddNoCarry ⨾
mxDescending ⨾ cxCascade` — every one of which was already ∀-layout.
★ FUEL 4, not 7: `g25Rank "gLoop1" = 3` (`Inline.lean:340`) because `gLoop1` has NO step gadget —
its deepest callee is `gidneyAddNoCarry` at rank 2.  Fuel = rank + 1 throughout. -/

def gLoop1On (bigW1E w1E dE expE dlogE addrE ppE tOffE cbE : GExpr) : Circ :=
  Circ.expand envD 4
    (Circ.call "gLoop1" [bigW1E, w1E, dE, expE, dlogE, addrE, ppE, tOffE, cbE])

/-- ★★★★★ **THE FACTORS EQUATION FOR `gLoop1`** — by `rfl`. -/
theorem gLoop1_factors (bigW1E w1E dE expE dlogE addrE ppE tOffE cbE : GExpr) :
    gLoop1On bigW1E w1E dE expE dlogE addrE ppE tOffE cbE =
      Circ.forRange "j" (GExpr.lit 0) bigW1E
        (Circ.seq
          (cxCascadeOn w1E (GExpr.lit 1)
            (GExpr.add expE (GExpr.mul (GExpr.var "j") w1E)) (GExpr.lit 1) addrE)
          (Circ.seq
            (Circ.expand envD 2
              (Circ.call "lookupPP"
                [w1E, dE, addrE, ppE, dlogE, GExpr.lit 3,
                 GExpr.add tOffE
                   (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) w1E))]))
            (Circ.seq (Circ.embed dlogE (addNoCarryOn dE cbE))
              (Circ.seq (mxSweepOn dE dlogE (GExpr.lit 3))
                (cxCascadeOn w1E (GExpr.lit 1)
                  (GExpr.add expE (GExpr.mul (GExpr.var "j") w1E)) (GExpr.lit 1) addrE))))) :=
  rfl

theorem gLoop1On_dFrag (bigW1E w1E dE expE dlogE addrE ppE tOffE cbE : GExpr) :
    dFrag (gLoop1On bigW1E w1E dE expE dlogE addrE ppE tOffE cbE) = true := by
  rw [gLoop1_factors, dFrag_forRange_iff]
  refine dFrag_seq_of rfl rfl rfl (cxCascadeOn_dFrag _ _ _ _ _)
    (dFrag_seq_of rfl rfl rfl (lookupOn_dFrag _ _ _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl ?_
        (dFrag_seq_of rfl rfl rfl (mxSweepOn_dFrag _ _ _) (cxCascadeOn_dFrag _ _ _ _ _))))
  rw [dFrag_embed_iff]
  exact addNoCarryOn_dFrag _ _

/-- ★★★★★ **`gLoop1`'s WIRE CONDITIONS, ∀ LAYOUT.**  One binder; the only per-iteration band is the
exponent-window cascade, since window `j` reads a different slice of `Q_exponent` each round. -/
theorem gLoop1On_dSafe
    (dim off NW WW D EXP DL AD PP : Nat)
    (bigW1E w1E dE expE dlogE addrE ppE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hbw : bigW1E.eval env aenv = NW) (hw1 : w1E.eval env aenv = WW)
    (hdv : dE.eval env aenv = D) (hexp : expE.eval env aenv = EXP)
    (hdlog : dlogE.eval env aenv = DL) (hadr : addrE.eval env aenv = AD)
    (hpp : ppE.eval env aenv = PP)
    -- ⚠ non-capture w.r.t. the loop binder
    (hw1Lj : AvoidsVar w1E "j") (hdLj : AvoidsVar dE "j") (hexpLj : AvoidsVar expE "j")
    (hdlogLj : AvoidsVar dlogE "j") (hadrLj : AvoidsVar addrE "j") (hppLj : AvoidsVar ppE "j")
    -- the callees' binders
    (hw1i : AvoidsVar w1E "i") (hexpi : AvoidsVar expE "i")
    (hadri : AvoidsVar addrE "i") (hadrS : AvoidsVar addrE "S")
    (hppi : AvoidsVar ppE "i") (hppS : AvoidsVar ppE "S") (hppjO : AvoidsVar ppE "jOut")
    (hdS : AvoidsVar dE "S") (hdk : AvoidsVar dE "k")
    (hdlogS : AvoidsVar dlogE "S") (hdlogjO : AvoidsVar dlogE "jOut")
    (hdlogk : AvoidsVar dlogE "k")
    -- bands
    (hd : 0 < dim) (hWW : 0 < WW) (hD : 1 ≤ D)
    (hppcap : off + PP + 2 ^ WW ≤ dim) (hadcap : off + AD + WW ≤ dim)
    (hdisj : PP + 2 ^ WW ≤ AD ∨ AD + WW ≤ PP)
    (hout : ∀ j, j < D → off + (DL + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ WW → j < D → PP + S ≠ DL + 3 * j)
    (hdlband : ∀ i, i ≤ D → off + DL + (3 * i + 2) < dim)
    (hcas : ∀ jj, jj < NW → ∀ i, i < WW →
      off + (EXP + jj * WW + 1 * i) < dim ∧ off + (AD + 1 * i) < dim
      ∧ EXP + jj * WW + 1 * i ≠ AD + 1 * i) :
    dSafe dim off (gLoop1On bigW1E w1E dE expE dlogE addrE ppE tOffE cbE) env aenv := by
  rw [gLoop1_factors]
  refine dSafe_forRange_of hd (fun kj hkj => ?_)
  have hjb : kj < NW := by
    have h0 : kj < GExpr.eval env aenv bigW1E - GExpr.eval env aenv (GExpr.lit 0) := hkj
    simp only [GExpr.eval, hbw] at h0
    omega
  have e1w1 : w1E.eval (("j", (0 : Nat) + kj) :: env) aenv = WW := by
    rw [eval_cons_of_avoids w1E hw1Lj env aenv ((0 : Nat) + kj), hw1]
  have e1d : dE.eval (("j", (0 : Nat) + kj) :: env) aenv = D := by
    rw [eval_cons_of_avoids dE hdLj env aenv ((0 : Nat) + kj), hdv]
  have e1exp : expE.eval (("j", (0 : Nat) + kj) :: env) aenv = EXP := by
    rw [eval_cons_of_avoids expE hexpLj env aenv ((0 : Nat) + kj), hexp]
  have e1dlog : dlogE.eval (("j", (0 : Nat) + kj) :: env) aenv = DL := by
    rw [eval_cons_of_avoids dlogE hdlogLj env aenv ((0 : Nat) + kj), hdlog]
  have e1adr : addrE.eval (("j", (0 : Nat) + kj) :: env) aenv = AD := by
    rw [eval_cons_of_avoids addrE hadrLj env aenv ((0 : Nat) + kj), hadr]
  have e1pp : ppE.eval (("j", (0 : Nat) + kj) :: env) aenv = PP := by
    rw [eval_cons_of_avoids ppE hppLj env aenv ((0 : Nat) + kj), hpp]
  -- ⚠ Do NOT prove this with full `simp`: it normalises `0 + kj → kj` in the GOAL's environment
  -- while the transports above are stated at `0 + kj`, and the two become different atoms.
  have hjv : (GExpr.var "j").eval (("j", (0 : Nat) + kj) :: env) aenv = kj := by
    simp [GExpr.eval]
  have ecb : (GExpr.add expE (GExpr.mul (GExpr.var "j") w1E)).eval
      (("j", (0 : Nat) + kj) :: env) aenv = EXP + kj * WW := by
    show expE.eval (("j", (0 : Nat) + kj) :: env) aenv
        + (GExpr.var "j").eval (("j", (0 : Nat) + kj) :: env) aenv
          * w1E.eval (("j", (0 : Nat) + kj) :: env) aenv = EXP + kj * WW
    rw [e1exp, e1w1, hjv]
  have hcx : dSafe dim off
      (cxCascadeOn w1E (GExpr.lit 1) (GExpr.add expE (GExpr.mul (GExpr.var "j") w1E))
        (GExpr.lit 1) addrE) (("j", (0 : Nat) + kj) :: env) aenv :=
    cxCascadeOn_dSafe dim off WW 1 (EXP + kj * WW) 1 AD w1E (GExpr.lit 1)
      (GExpr.add expE (GExpr.mul (GExpr.var "j") w1E)) (GExpr.lit 1) addrE _ aenv
      e1w1 rfl ecb rfl e1adr
      (by simp [AvoidsVar, GExpr.freeVars])
      (by simpa [AvoidsVar, GExpr.freeVars] using ⟨hexpi, hw1i⟩)
      (by simp [AvoidsVar, GExpr.freeVars]) hadri hd (hcas kj hjb)
  refine dSafe_seq_of rfl rfl rfl hcx (dSafe_seq_of rfl rfl rfl ?_
    (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_ hcx)))
  · exact lookupOn_dSafe dim off WW D AD PP DL 3 w1E dE addrE ppE dlogE (GExpr.lit 3) _ _ aenv
      e1w1 e1d e1adr e1pp e1dlog rfl
      hadri hadrS hppi hppS hppjO hdS hdlogS hdlogjO
      (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
      hd hWW hppcap hadcap hdisj hout hsep
  · show dSafe dim (off + dlogE.eval (("j", (0 : Nat) + kj) :: env) aenv)
      (addNoCarryOn dE cbE) (("j", (0 : Nat) + kj) :: env) aenv
    rw [e1dlog]
    exact addNoCarryOn_dSafe dim (off + DL) D dE cbE _ aenv e1d hdk hd hD
      (fun i hi => by have := hdlband i hi; omega)
  · exact mxSweepOn_dSafe dim off D DL 3 dE dlogE (GExpr.lit 3) _ aenv e1d e1dlog rfl
      hdk hdlogk (by simp [AvoidsVar, GExpr.freeVars]) hd hout

/-- ★★★★★ **`gLoop1`'s DENSITY CHANNEL, ∀ LAYOUT.** -/
theorem gLoop1On_channel (dim off : Nat) (hd : 0 < dim)
    (bigW1E w1E dE expE dlogE addrE ppE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gLoop1On bigW1E w1E dE expE dlogE addrE ppE tOffE cbE) env aenv) :
    ∃ C : BaseCom dim,
      (gLoop1On bigW1E w1E dE expE dlogE addrE ppE tOffE cbE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gLoop1On bigW1E w1E dE expE dlogE addrE ppE tOffE cbE) env f) :=
  dFrag_channel_dSem dim hd _ (gLoop1On_dFrag _ _ _ _ _ _ _ _ _) aenv env off hsafe

/-! ## §20. ★★★★★ THE L2 LAYER — `gLoop2Step` / `gLoop2` AND `gUnloop2Step` / `gUnloop2`

The long-division column.  Both step gadgets are TWO embedded limbs and both loops are bare
`forRange`s, so this whole layer is the smallest of the five.

⚠ THE TWO STEPS ARE NOT EACH OTHER'S LIMBS REVERSED — `gUnloop2Step` runs the gated add-back FIRST
and at a DIFFERENT constant (`2^n − modulus·2^(n−cl)` vs `modulus·2^(n−cl)`), and its loop index
ASCENDS (`cl + t`) where `gLoop2`'s DESCENDS (`(D−1) − t`).  The frozen file's own comment at
`:845-846` records that reading them as mirror images was a previous error.  The `rfl` anchors below
are what keep that honest. -/

def gLoop2StepOn (nE clE modE dlogE cbE : GExpr) : Circ :=
  Circ.expand envD 6 (Circ.call "gLoop2Step" [nE, clE, modE, dlogE, cbE])

theorem gLoop2Step_factors (nE clE modE dlogE cbE : GExpr) :
    gLoop2StepOn nE clE modE dlogE cbE =
      Circ.seq
        (Circ.embed dlogE
          (addConstMeasuredOn (GExpr.add nE (GExpr.lit 1))
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.add nE (GExpr.lit 1)))
              (GExpr.mul modE (GExpr.pow (GExpr.lit 2) (GExpr.sub nE clE)))) cbE))
        (Circ.embed dlogE
          (condAddPNCOn nE (valAtE (GExpr.lit 0) nE)
            (GExpr.mul modE (GExpr.pow (GExpr.lit 2) (GExpr.sub nE clE))) cbE)) := rfl

theorem gLoop2StepOn_dFrag (nE clE modE dlogE cbE : GExpr) :
    dFrag (gLoop2StepOn nE clE modE dlogE cbE) = true := by
  rw [gLoop2Step_factors]
  refine dFrag_seq_of rfl rfl rfl ?_ ?_
  · rw [dFrag_embed_iff]; exact addConstMeasuredOn_dFrag _ _ _
  · rw [dFrag_embed_iff]; exact condAddPNCOn_dFrag _ _ _ _

def gUnloop2StepOn (nE clE modE dlogE cbE : GExpr) : Circ :=
  Circ.expand envD 6 (Circ.call "gUnloop2Step" [nE, clE, modE, dlogE, cbE])

theorem gUnloop2Step_factors (nE clE modE dlogE cbE : GExpr) :
    gUnloop2StepOn nE clE modE dlogE cbE =
      Circ.seq
        (Circ.embed dlogE
          (condAddPNCOn nE (valAtE (GExpr.lit 0) nE)
            (GExpr.sub (GExpr.pow (GExpr.lit 2) nE)
              (GExpr.mul modE (GExpr.pow (GExpr.lit 2) (GExpr.sub nE clE)))) cbE))
        (Circ.embed dlogE
          (addConstMeasuredOn (GExpr.add nE (GExpr.lit 1))
            (GExpr.mul modE (GExpr.pow (GExpr.lit 2) (GExpr.sub nE clE))) cbE)) := rfl

theorem gUnloop2StepOn_dFrag (nE clE modE dlogE cbE : GExpr) :
    dFrag (gUnloop2StepOn nE clE modE dlogE cbE) = true := by
  rw [gUnloop2Step_factors]
  refine dFrag_seq_of rfl rfl rfl ?_ ?_
  · rw [dFrag_embed_iff]; exact condAddPNCOn_dFrag _ _ _ _
  · rw [dFrag_embed_iff]; exact addConstMeasuredOn_dFrag _ _ _

def gLoop2On (dE clE modE dlogE cbE : GExpr) : Circ :=
  Circ.expand envD 7 (Circ.call "gLoop2" [dE, clE, modE, dlogE, cbE])

/-- ★ `n` DESCENDS: the body is called at `(D − 1) − t`. -/
theorem gLoop2_factors (dE clE modE dlogE cbE : GExpr) :
    gLoop2On dE clE modE dlogE cbE =
      Circ.forRange "t" (GExpr.lit 0) (GExpr.sub dE clE)
        (gLoop2StepOn (GExpr.sub (GExpr.sub dE (GExpr.lit 1)) (GExpr.var "t"))
          clE modE dlogE cbE) := rfl

theorem gLoop2On_dFrag (dE clE modE dlogE cbE : GExpr) :
    dFrag (gLoop2On dE clE modE dlogE cbE) = true := by
  rw [gLoop2_factors, dFrag_forRange_iff]
  exact gLoop2StepOn_dFrag _ _ _ _ _

def gUnloop2On (dE clE modE dlogE cbE : GExpr) : Circ :=
  Circ.expand envD 7 (Circ.call "gUnloop2" [dE, clE, modE, dlogE, cbE])

/-- ★ `n` ASCENDS: the body is called at `cl + t`. -/
theorem gUnloop2_factors (dE clE modE dlogE cbE : GExpr) :
    gUnloop2On dE clE modE dlogE cbE =
      Circ.forRange "t" (GExpr.lit 0) (GExpr.sub dE clE)
        (gUnloop2StepOn (GExpr.add clE (GExpr.var "t")) clE modE dlogE cbE) := rfl

theorem gUnloop2On_dFrag (dE clE modE dlogE cbE : GExpr) :
    dFrag (gUnloop2On dE clE modE dlogE cbE) = true := by
  rw [gUnloop2_factors, dFrag_forRange_iff]
  exact gUnloop2StepOn_dFrag _ _ _ _ _

/-- ★★★★★ **`gLoop2Step`'s WIRE CONDITIONS, ∀ LAYOUT.**  One band serves both limbs, because both
run in the keystone frame at `off + DL` and the wider one is the `n+1`-bit subtract. -/
theorem gLoop2StepOn_dSafe (dim off N DL : Nat) (nE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hn : nE.eval env aenv = N) (hdlog : dlogE.eval env aenv = DL)
    (hnk : AvoidsVar nE "k") (hnb : AvoidsVar nE "b")
    (hd : 0 < dim) (hN : 1 ≤ N)
    (hband : ∀ i, i ≤ N + 1 → off + DL + (3 * i + 2) < dim) :
    dSafe dim off (gLoop2StepOn nE clE modE dlogE cbE) env aenv := by
  rw [gLoop2Step_factors]
  refine dSafe_seq_of rfl rfl rfl ?_ ?_
  · show dSafe dim (off + dlogE.eval env aenv)
      (addConstMeasuredOn (GExpr.add nE (GExpr.lit 1)) _ cbE) env aenv
    rw [hdlog]
    exact addConstMeasuredOn_dSafe dim (off + DL) (N + 1) (GExpr.add nE (GExpr.lit 1)) _ cbE
      env aenv (by simp [GExpr.eval, hn])
      (by simpa [AvoidsVar, GExpr.freeVars] using hnk) hd (by omega)
      (fun i hi => by have := hband i hi; omega)
  · show dSafe dim (off + dlogE.eval env aenv)
      (condAddPNCOn nE (valAtE (GExpr.lit 0) nE) _ cbE) env aenv
    rw [hdlog]
    exact condAddPNCOn_dSafe dim (off + DL) N (3 * N + 1) nE (valAtE (GExpr.lit 0) nE) _ cbE
      env aenv hn (by simp [valAtE, GExpr.eval, hn])
      (by simpa [AvoidsVar, GExpr.freeVars, valAtE] using hnb) hnk hd hN
      (by have := hband N (by omega); omega)
      (fun b hb => ⟨by have := hband b (by omega); omega, by omega⟩)
      (fun i hi => by have := hband i (by omega); omega)

/-- ★★★★★ **`gUnloop2Step`'s WIRE CONDITIONS, ∀ LAYOUT** — the same two limbs in the OPPOSITE order
and at different constants; `dSafe` sees neither constant, so the bands coincide. -/
theorem gUnloop2StepOn_dSafe (dim off N DL : Nat) (nE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hn : nE.eval env aenv = N) (hdlog : dlogE.eval env aenv = DL)
    (hnk : AvoidsVar nE "k") (hnb : AvoidsVar nE "b")
    (hd : 0 < dim) (hN : 1 ≤ N)
    (hband : ∀ i, i ≤ N + 1 → off + DL + (3 * i + 2) < dim) :
    dSafe dim off (gUnloop2StepOn nE clE modE dlogE cbE) env aenv := by
  rw [gUnloop2Step_factors]
  refine dSafe_seq_of rfl rfl rfl ?_ ?_
  · show dSafe dim (off + dlogE.eval env aenv)
      (condAddPNCOn nE (valAtE (GExpr.lit 0) nE) _ cbE) env aenv
    rw [hdlog]
    exact condAddPNCOn_dSafe dim (off + DL) N (3 * N + 1) nE (valAtE (GExpr.lit 0) nE) _ cbE
      env aenv hn (by simp [valAtE, GExpr.eval, hn])
      (by simpa [AvoidsVar, GExpr.freeVars, valAtE] using hnb) hnk hd hN
      (by have := hband N (by omega); omega)
      (fun b hb => ⟨by have := hband b (by omega); omega, by omega⟩)
      (fun i hi => by have := hband i (by omega); omega)
  · show dSafe dim (off + dlogE.eval env aenv)
      (addConstMeasuredOn (GExpr.add nE (GExpr.lit 1)) _ cbE) env aenv
    rw [hdlog]
    exact addConstMeasuredOn_dSafe dim (off + DL) (N + 1) (GExpr.add nE (GExpr.lit 1)) _ cbE
      env aenv (by simp [GExpr.eval, hn])
      (by simpa [AvoidsVar, GExpr.freeVars] using hnk) hd (by omega)
      (fun i hi => by have := hband i hi; omega)

/-- ★★★★★ **`gLoop2`'s WIRE CONDITIONS, ∀ LAYOUT.**  ★ ONE band `∀ i ≤ D` covers every iteration:
the step at round `t` runs at width `(D−1)−t + 1 ≤ D`.  `1 ≤ cl` is what makes the DESCENDING index
stay at or above 1, which the step needs. -/
theorem gLoop2On_dSafe (dim off D CL DL : Nat) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hdv : dE.eval env aenv = D) (hcl : clE.eval env aenv = CL)
    (hdlog : dlogE.eval env aenv = DL)
    (hdLt : AvoidsVar dE "t") (hdlogLt : AvoidsVar dlogE "t")
    (hdk : AvoidsVar dE "k") (hdb : AvoidsVar dE "b")
    (hd : 0 < dim) (hCL : 1 ≤ CL)
    (hband : ∀ i, i ≤ D → off + DL + (3 * i + 2) < dim) :
    dSafe dim off (gLoop2On dE clE modE dlogE cbE) env aenv := by
  rw [gLoop2_factors]
  refine dSafe_forRange_of hd (fun kt hkt => ?_)
  have hkb : kt < D - CL := by
    have h0 : kt < GExpr.eval env aenv (GExpr.sub dE clE)
        - GExpr.eval env aenv (GExpr.lit 0) := hkt
    simp only [GExpr.eval, hdv, hcl] at h0
    omega
  have e1d : dE.eval (("t", (0 : Nat) + kt) :: env) aenv = D := by
    rw [eval_cons_of_avoids dE hdLt env aenv ((0 : Nat) + kt), hdv]
  have e1dlog : dlogE.eval (("t", (0 : Nat) + kt) :: env) aenv = DL := by
    rw [eval_cons_of_avoids dlogE hdlogLt env aenv ((0 : Nat) + kt), hdlog]
  have htv : (GExpr.var "t").eval (("t", (0 : Nat) + kt) :: env) aenv = kt := by
    simp [GExpr.eval]
  have en : (GExpr.sub (GExpr.sub dE (GExpr.lit 1)) (GExpr.var "t")).eval
      (("t", (0 : Nat) + kt) :: env) aenv = D - 1 - kt := by
    show dE.eval (("t", (0 : Nat) + kt) :: env) aenv - 1
        - (GExpr.var "t").eval (("t", (0 : Nat) + kt) :: env) aenv = D - 1 - kt
    rw [e1d, htv]
  exact gLoop2StepOn_dSafe dim off (D - 1 - kt) DL _ clE modE dlogE cbE _ aenv en e1dlog
    (by simpa [AvoidsVar, GExpr.freeVars] using hdk)
    (by simpa [AvoidsVar, GExpr.freeVars] using hdb)
    hd (by omega) (fun i hi => by have := hband i (by omega); omega)

/-- ★★★★★ **`gUnloop2`'s WIRE CONDITIONS, ∀ LAYOUT** — the index ASCENDS (`cl + t`). -/
theorem gUnloop2On_dSafe (dim off D CL DL : Nat) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hdv : dE.eval env aenv = D) (hcl : clE.eval env aenv = CL)
    (hdlog : dlogE.eval env aenv = DL)
    (hdLt : AvoidsVar dE "t") (hclLt : AvoidsVar clE "t") (hdlogLt : AvoidsVar dlogE "t")
    (hclk : AvoidsVar clE "k") (hclb : AvoidsVar clE "b")
    (hd : 0 < dim) (hCL : 1 ≤ CL)
    (hband : ∀ i, i ≤ D → off + DL + (3 * i + 2) < dim) :
    dSafe dim off (gUnloop2On dE clE modE dlogE cbE) env aenv := by
  rw [gUnloop2_factors]
  refine dSafe_forRange_of hd (fun kt hkt => ?_)
  have hkb : kt < D - CL := by
    have h0 : kt < GExpr.eval env aenv (GExpr.sub dE clE)
        - GExpr.eval env aenv (GExpr.lit 0) := hkt
    simp only [GExpr.eval, hdv, hcl] at h0
    omega
  have e1cl : clE.eval (("t", (0 : Nat) + kt) :: env) aenv = CL := by
    rw [eval_cons_of_avoids clE hclLt env aenv ((0 : Nat) + kt), hcl]
  have e1dlog : dlogE.eval (("t", (0 : Nat) + kt) :: env) aenv = DL := by
    rw [eval_cons_of_avoids dlogE hdlogLt env aenv ((0 : Nat) + kt), hdlog]
  have htv : (GExpr.var "t").eval (("t", (0 : Nat) + kt) :: env) aenv = kt := by
    simp [GExpr.eval]
  have en : (GExpr.add clE (GExpr.var "t")).eval (("t", (0 : Nat) + kt) :: env) aenv = CL + kt := by
    show clE.eval (("t", (0 : Nat) + kt) :: env) aenv
        + (GExpr.var "t").eval (("t", (0 : Nat) + kt) :: env) aenv = CL + kt
    rw [e1cl, htv]
  exact gUnloop2StepOn_dSafe dim off (CL + kt) DL _ clE modE dlogE cbE _ aenv en e1dlog
    (by simpa [AvoidsVar, GExpr.freeVars] using hclk)
    (by simpa [AvoidsVar, GExpr.freeVars] using hclb)
    hd (by omega) (fun i hi => by have := hband i (by omega); omega)

/-- ★★★★★ **THE L2 CHANNELS, ∀ LAYOUT.** -/
theorem gLoop2On_channel (dim off : Nat) (hd : 0 < dim) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gLoop2On dE clE modE dlogE cbE) env aenv) :
    ∃ C : BaseCom dim, (gLoop2On dE clE modE dlogE cbE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (gLoop2On dE clE modE dlogE cbE) env f) :=
  dFrag_channel_dSem dim hd _ (gLoop2On_dFrag _ _ _ _ _) aenv env off hsafe

theorem gUnloop2On_channel (dim off : Nat) (hd : 0 < dim) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gUnloop2On dE clE modE dlogE cbE) env aenv) :
    ∃ C : BaseCom dim, (gUnloop2On dE clE modE dlogE cbE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (gUnloop2On dE clE modE dlogE cbE) env f) :=
  dFrag_channel_dSem dim hd _ (gUnloop2On_dFrag _ _ _ _ _) aenv env off hsafe

/-! ## §21. ★★★★★ THE PER-PRIME BODY — the six loops, sequenced

`gOnePrime` (`Gidney2025Direct.lean:1315`) IS the composition of the six loop layers, in the
Python's order: `loop1 ; loop2 ; loop3 ; loop4 ; unloop3 ; unloop2`.  Every one of the six now has
`_factors` / `_dFrag` / `_dSafe` / `_channel`, so this rung is pure assembly.

⚠ THE TABLE-OFFSET EXPRESSIONS ARE `private` in the frozen module, so they cannot be NAMED here.
They are therefore existentially quantified below — which costs nothing, because §14c already pins
that no `dSafe` hypothesis of any loop mentions its table offset.
★ AND THE EXISTENTIAL IS NOT SLACK: `t3c` appears TWICE — as `gLoop3`'s table offset and as
`gUnloop3`'s `ventC` — so `rfl` only succeeds if those two frozen expressions are literally the same
term.  That is the paper's "unloop3 pays the vent loop3 pushed", checked rather than asserted. -/

def gOnePrimeOn (iE : GExpr) : Circ := Circ.expand envD 7 (gOnePrime iE)

theorem gOnePrime_factors (iE : GExpr) :
    ∃ t1 t3c t4 t3b t3a : GExpr,
      gOnePrimeOn iE =
        Circ.seq
          (gLoop1On (GExpr.var "W1") (GExpr.var "w1") (GExpr.var "D") (GExpr.var "expBase")
            (GExpr.var "dlogBase") (GExpr.var "addrBase") (GExpr.var "ppBase") t1
            (GExpr.var "cb"))
          (Circ.seq
            (gLoop2On (GExpr.var "D") (GExpr.var "cl") (GExpr.idx "Pm1" iE)
              (GExpr.var "dlogBase") (GExpr.var "cb"))
            (Circ.seq
              (gLoop3On (GExpr.var "w3") (GExpr.var "W3a") (GExpr.var "W3b") (GExpr.var "ell")
                (GExpr.idx "Pmod" iE) (GExpr.var "dlogBase") (GExpr.var "resBase")
                (GExpr.var "addrBase") (GExpr.var "ppBase") (GExpr.var "helpBase") t3c
                (GExpr.var "cb"))
              (Circ.seq
                (gLoop4On (GExpr.var "w4") (GExpr.var "W4") (GExpr.var "f") (GExpr.var "trunc")
                  (GExpr.var "resBase") (GExpr.var "accBase") (GExpr.var "addrBase")
                  (GExpr.var "ppBase") t4 (GExpr.var "cb"))
                (Circ.seq
                  (gUnloop3On (GExpr.var "w3") (GExpr.var "W3a") (GExpr.var "W3b")
                    (GExpr.var "ell") (GExpr.idx "Pmod" iE) (GExpr.var "dlogBase")
                    (GExpr.var "resBase") (GExpr.var "addrBase") (GExpr.var "ppBase")
                    (GExpr.var "helpBase") t3b t3c t3a (GExpr.var "cb"))
                  (gUnloop2On (GExpr.var "D") (GExpr.var "cl") (GExpr.idx "Pm1" iE)
                    (GExpr.var "dlogBase") (GExpr.var "cb")))))) :=
  ⟨_, _, _, _, _, rfl⟩

/-- ★★★★★ **THE WHOLE PER-PRIME BODY IS IN THE DIAGONAL FRAGMENT** — all six loops at once. -/
theorem gOnePrimeOn_dFrag (iE : GExpr) : dFrag (gOnePrimeOn iE) = true := by
  obtain ⟨t1, t3c, t4, t3b, t3a, h⟩ := gOnePrime_factors iE
  rw [h]
  exact dFrag_seq_of rfl rfl rfl (gLoop1On_dFrag _ _ _ _ _ _ _ _ _)
    (dFrag_seq_of rfl rfl rfl (gLoop2On_dFrag _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl (gLoop3On_dFrag _ _ _ _ _ _ _ _ _ _ _ _)
        (dFrag_seq_of rfl rfl rfl (gLoop4On_dFrag _ _ _ _ _ _ _ _ _ _)
          (dFrag_seq_of rfl rfl rfl (gUnloop3On_dFrag _ _ _ _ _ _ _ _ _ _ _ _ _ _)
            (gUnloop2On_dFrag _ _ _ _ _)))))

/-- ★★★★★ **THE PER-PRIME BODY'S WIRE CONDITIONS — ALL SIX LOOPS AT ONCE, ∀ LAYOUT.**

The union of the six loops' bundles.  ★ Every `AvoidsVar` obligation discharges automatically here:
`gOnePrime` instantiates each loop at a DISTINCT variable name (`"w3"`, `"dlogBase"`, …), and none
of those names is a callee binder (`i`, `j`, `k`, `t`, `b`, `S`, `mL`, `mH`, `jOut`).  So the whole
non-capture side of five layers collapses to `simp [AvoidsVar, GExpr.freeVars]`, and what is left is
exactly the LAYOUT: the register bases, their bands, and the two per-window cascade conditions.

⚠ Some hypotheses below are derivable from others (e.g. `hout1` from `hdlband`); they are stated
separately so each cites the band its own callee names, rather than making the caller re-derive. -/
theorem gOnePrimeOn_dSafe
    (dim off NW1 WW1 D EXP DL AD PP CL W3 A3 B3 L RS HP W4 BW4 F AC : Nat)
    (iE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    -- values of the twenty top-level parameter names
    (vW1 : (GExpr.var "W1").eval env aenv = NW1)
    (vw1 : (GExpr.var "w1").eval env aenv = WW1)
    (vD : (GExpr.var "D").eval env aenv = D)
    (vexp : (GExpr.var "expBase").eval env aenv = EXP)
    (vdlog : (GExpr.var "dlogBase").eval env aenv = DL)
    (vaddr : (GExpr.var "addrBase").eval env aenv = AD)
    (vpp : (GExpr.var "ppBase").eval env aenv = PP)
    (vcl : (GExpr.var "cl").eval env aenv = CL)
    (vw3 : (GExpr.var "w3").eval env aenv = W3)
    (vW3a : (GExpr.var "W3a").eval env aenv = A3)
    (vW3b : (GExpr.var "W3b").eval env aenv = B3)
    (vell : (GExpr.var "ell").eval env aenv = L)
    (vres : (GExpr.var "resBase").eval env aenv = RS)
    (vhelp : (GExpr.var "helpBase").eval env aenv = HP)
    (vw4 : (GExpr.var "w4").eval env aenv = W4)
    (vW4 : (GExpr.var "W4").eval env aenv = BW4)
    (vf : (GExpr.var "f").eval env aenv = F)
    (vacc : (GExpr.var "accBase").eval env aenv = AC)
    -- global
    (hd : 0 < dim) (hW3pos : 0 < W3) (hW4pos : 0 < W4) (hWW1pos : 0 < WW1)
    (hD : 1 ≤ D) (hCL : 1 ≤ CL) (hL : 1 ≤ L) (hF : 1 ≤ F)
    (hresHelp : RS ≠ HP)
    -- the `Q_dlog` band (loop1's lookup output, loop2/unloop2's long-division frame)
    (hdlband : ∀ i, i ≤ D → off + DL + (3 * i + 2) < dim)
    (hout1 : ∀ j, j < D → off + (DL + 3 * j) < dim)
    -- loop1's address/product bands, at window width `w1`
    (hppcap1 : off + PP + 2 ^ WW1 ≤ dim) (hadcap1 : off + AD + WW1 ≤ dim)
    (hdisj1 : PP + 2 ^ WW1 ≤ AD ∨ AD + WW1 ≤ PP)
    (hsep1 : ∀ S j, S < 2 ^ WW1 → j < D → PP + S ≠ DL + 3 * j)
    (hcasE : ∀ jj, jj < NW1 → ∀ i, i < WW1 →
      off + (EXP + jj * WW1 + 1 * i) < dim ∧ off + (AD + 1 * i) < dim
      ∧ EXP + jj * WW1 + 1 * i ≠ AD + 1 * i)
    -- the loop3 / unloop3 column, at address width `2·w3`
    (hppcap3 : off + PP + 2 ^ (2 * W3) ≤ dim) (hadcap3 : off + AD + 2 * W3 ≤ dim)
    (hdisj3 : PP + 2 ^ (2 * W3) ≤ AD ∨ AD + 2 * W3 ≤ PP)
    (hres1 : ∀ jj, jj < L + 1 → off + (RS + 1 + 3 * jj) < dim)
    (hsepR : ∀ S jj, S < 2 ^ (2 * W3) → jj < L + 1 → PP + S ≠ RS + 1 + 3 * jj)
    (hout3 : ∀ jj, jj < L + 1 → off + (HP + 3 * jj) < dim)
    (hsep3 : ∀ S jj, S < 2 ^ (2 * W3) → jj < L + 1 → PP + S ≠ HP + 3 * jj)
    (hhelpband : ∀ i, i ≤ L + 1 → off + HP + (3 * i + 2) < dim)
    (hcifg3 : off + (3 * (L + 1) + 2) < dim)
    (hpro : ∀ i, i < 2 * W3 → off + (DL + 1 + 3 * i) < dim ∧ off + (AD + 1 * i) < dim
              ∧ DL + 1 + 3 * i ≠ AD + 1 * i)
    (hcasD : ∀ jj, 2 ≤ jj → jj < A3 → ∀ i, i < W3 →
      off + (DL + (3 * (jj * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + W3 + 1 * i) < dim
      ∧ DL + (3 * (jj * W3) + 1) + 3 * i ≠ AD + W3 + 1 * i)
    (hcasR : ∀ kk, kk < B3 → ∀ i, i < W3 →
      off + (RS + (3 * (kk * W3) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ RS + (3 * (kk * W3) + 1) + 3 * i ≠ AD + 1 * i)
    -- unloop3's vent, at half-width `w3`
    (hvplcap3 : off + PP + 2 ^ W3 ≤ dim)
    (hvphcap3 : off + (PP + 2 ^ W3) + 2 ^ W3 ≤ dim)
    (hvadrlo3 : off + AD + W3 ≤ dim) (hvadrhi3 : off + (AD + W3) + W3 ≤ dim)
    (hvdlo3 : PP + 2 ^ W3 ≤ AD ∨ AD + W3 ≤ PP)
    (hvdhi3 : (PP + 2 ^ W3) + 2 ^ W3 ≤ AD + W3 ∨ (AD + W3) + W3 ≤ PP + 2 ^ W3)
    (hvflip3 : ∀ mL mH, mL < 2 ^ W3 → mH < 2 ^ W3 →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ W3) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ W3) + mH)
    -- the loop4 column, at window width `w4`
    (hppcap4 : off + PP + 2 ^ W4 ≤ dim) (hadcap4 : off + AD + W4 ≤ dim)
    (hdisj4 : PP + 2 ^ W4 ≤ AD ∨ AD + W4 ≤ PP)
    (hout4 : ∀ j, j < F + 1 → off + (AC + 3 * j) < dim)
    (hsep4 : ∀ S j, S < 2 ^ W4 → j < F + 1 → PP + S ≠ AC + 3 * j)
    (haccband : ∀ i, i ≤ F + 1 → off + AC + (3 * i + 2) < dim)
    (hcifg4 : off + (3 * (F + 1) + 2) < dim)
    (hcasR4 : ∀ k, k < BW4 → ∀ i, i < W4 →
      off + (RS + (3 * (k * W4) + 1) + 3 * i) < dim
      ∧ off + (AD + 1 * i) < dim
      ∧ RS + (3 * (k * W4) + 1) + 3 * i ≠ AD + 1 * i)
    (hNlo4 : 0 < W4 / 2) (hNhi4 : 0 < W4 - W4 / 2)
    (hvplcap4 : off + PP + 2 ^ (W4 / 2) ≤ dim)
    (hvphcap4 : off + (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ dim)
    (hvadrlo4 : off + AD + W4 / 2 ≤ dim)
    (hvadrhi4 : off + (AD + W4 / 2) + (W4 - W4 / 2) ≤ dim)
    (hvdlo4 : PP + 2 ^ (W4 / 2) ≤ AD ∨ AD + W4 / 2 ≤ PP)
    (hvdhi4 : (PP + 2 ^ (W4 / 2)) + 2 ^ (W4 - W4 / 2) ≤ AD + W4 / 2
      ∨ (AD + W4 / 2) + (W4 - W4 / 2) ≤ PP + 2 ^ (W4 / 2))
    (hvflip4 : ∀ mL mH, mL < 2 ^ (W4 / 2) → mH < 2 ^ (W4 - W4 / 2) →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ (W4 / 2)) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ (W4 / 2)) + mH) :
    dSafe dim off (gOnePrimeOn iE) env aenv := by
  obtain ⟨t1, t3c, t4, t3b, t3a, hfac⟩ := gOnePrime_factors iE
  rw [hfac]
  refine dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_
    (dSafe_seq_of rfl rfl rfl ?_ (dSafe_seq_of rfl rfl rfl ?_
      (dSafe_seq_of rfl rfl rfl ?_ ?_))))
  · apply gLoop1On_dSafe dim off NW1 WW1 D EXP DL AD PP
    all_goals first
      | assumption
      | (simp [AvoidsVar, GExpr.freeVars]; done)
      | omega
  · apply gLoop2On_dSafe dim off D CL DL
    all_goals first
      | assumption
      | (simp [AvoidsVar, GExpr.freeVars]; done)
      | omega
  · apply gLoop3On_dSafe dim off W3 A3 B3 L DL RS AD PP HP
    all_goals first
      | assumption
      | (simp [AvoidsVar, GExpr.freeVars]; done)
      | omega
  · apply gLoop4On_dSafe dim off W4 BW4 F RS AD PP AC
    all_goals first
      | assumption
      | (simp [AvoidsVar, GExpr.freeVars]; done)
      | omega
  · apply gUnloop3On_dSafe dim off W3 A3 B3 L DL RS AD PP HP
    all_goals first
      | assumption
      | (simp [AvoidsVar, GExpr.freeVars]; done)
      | omega
  · apply gUnloop2On_dSafe dim off D CL DL
    all_goals first
      | assumption
      | (simp [AvoidsVar, GExpr.freeVars]; done)
      | omega

/-- ★★★★★★ **THE PER-PRIME BODY'S DENSITY CHANNEL, ∀ LAYOUT.**

This is the deepest rung the diagonal fragment reaches: the frozen `gOnePrime` — `loop1 ; loop2 ;
loop3 ; loop4 ; unloop3 ; unloop2`, every loop fully inlined from `envD`, at arbitrary device width,
offset, register placement and window schedule — LOWERS to a `BaseCom`, and its channel on any
computational basis state is exactly its `dSem` semantics.

⚠ READ THE SCOPE BEFORE QUOTING IT.  This says what the channel IS.  It does NOT say
(i) that the body computes a modular product — no VALUE claim is made anywhere in this column;
(ii) anything off the diagonal — `dSem_cannot_see_phase` (§5) proves the statement is blind to every
phase, and the vent exists to fix a phase;
(iii) anything about the enclosing algorithm, which is provably OUTSIDE this fragment (§22). -/
theorem gOnePrimeOn_channel (dim off : Nat) (hd : 0 < dim) (iE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (gOnePrimeOn iE) env aenv) :
    ∃ C : BaseCom dim, (gOnePrimeOn iE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool,
          c_eval C (pureOf dim f) = pureOf dim (dSem aenv off (gOnePrimeOn iE) env f) :=
  dFrag_channel_dSem dim hd _ (gOnePrimeOn_dFrag iE) aenv env off hsafe

/-! ## §22. ⚠⚠★★★★★ THE TOP LEVEL — AND WHY NO CHANNEL THEOREM CAN EXIST FOR IT

`gApproxModexp` (`Gidney2025Direct.lean:1332`) is

    forRange "b" 0 maskBits (H (accBase + 3b + 1))     -- py:23-27 `scatter=True`
    ⨾ forRange "i" 0 P (gOnePrime i)
    ⨾ gLoop1 …                                          -- the `|P|+1`-th call, the uncompute
    ⨾ mzDescending …                                    -- `Q_dlog.del_by_equal_to(0)`
    ⨾ forRange "j" 0 W1 (cxCascade ⨾ ventPhaseup ⨾ cxCascade)

⚠⚠ **ITS FIRST LIMB PUTS IT OUT OF THE FRAGMENT, AND THAT IS CORRECT, NOT A SHORTFALL.**  The
`scatter` allocation is a HADAMARD BAND: `Q_result` does not start at `|0…0⟩` but in a uniform
superposition over `[0, 2^maskBits)`.  `dFrag_refuses_h` (`CircMzFragment` §10) is already a theorem,
and a `pureOf → pureOf` statement about a Hadamard would be FALSE — a basis state does not go to a
basis state.  So the impossibility here is a property of the ALGORITHM's use of superposition, which
this whole column is honest about not seeing (§5), not a gap in the assembly.

★ WHAT IS PROVED INSTEAD, and it is the strongest true statement: the top level SPLITS into the
scatter band and a tail, the band is out of the fragment, and **the ENTIRE REST OF THE ALGORITHM —
every prime, all six loops, the uncompute, the deallocation and the closing vent — IS in it.** -/

theorem gApproxModexp_splits :
    ∃ scatter tail : Circ,
      Circ.expand envD 7 gApproxModexp = Circ.seq scatter tail
      ∧ dFrag scatter = false
      ∧ dFrag tail = true :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- ⚠★★★★★ …hence the top level itself is NOT in the fragment.  Stated so nobody looks for a
`gApproxModexp_channel` and concludes it was merely not attempted. -/
theorem gApproxModexp_not_in_fragment : dFrag (Circ.expand envD 7 gApproxModexp) = false := rfl

/-! ## §5. ⚠★★★★★ THE COHERENCE GAP, DELIMITED EXACTLY

Every theorem in this column is `pureOf → pureOf`.  That phrase is easy to nod past, so here is the
precise content of what it excludes, machine-checked rather than asserted.

`dSem` ERASES `Rz`.  It has to: on the computational-basis diagonal a phase is invisible
(§4b `rz_channel_pureOf`), so the diagonal genuinely cannot distinguish a rotation from a no-op.
`dSem_cannot_see_phase` below pins that two circuits with COMPLETELY different unitaries — a phase
gate and `skip` — have literally the same `dSem`.

⇒ Therefore `dFrag_channel_dSem` does NOT determine the channel.  It determines its diagonal.  Any
claim that needs interference — that the vent's phase correction is right, that a lookup leaves the
address in superposition, that the QFT sees the right relative phases — is OUTSIDE what this column
proves, and cannot be recovered from it by any amount of extra layout hypothesis.

⚠ THIS IS NOT A GAP THAT MORE OF THE SAME WORK CLOSES.  Closing it means a different target
semantics (one that tracks phase) and a different theorem shape.  It is stated here so nobody
mistakes 19/19 structural coverage plus ∀-layout wire conditions for semantic completeness. -/

theorem dSem_cannot_see_phase (aenv : ArrEnv) (off : Nat) (env : VarEnv) (q k : GExpr)
    (f : Nat → Bool) :
    dSem aenv off (Circ.Rz q k) env f = dSem aenv off Circ.skip env f := rfl

/-- …and the same for a controlled phase, which is the form the vent actually emits. -/
theorem dSem_cannot_see_controlled_phase (aenv : ArrEnv) (off : Nat) (env : VarEnv)
    (a b : GExpr) (f : Nat → Bool) :
    dSem aenv off (Circ.CZ a b) env f = dSem aenv off Circ.skip env f := rfl

/-! ## §6. ⚠ STATUS — what this module closes, and what is still open

CLOSED ∀ LAYOUT (no `rfl` on a closed term, no fixed `dim`, no witness):
* `powerProductRelease` — wire conditions and channel, and from `Valid` + `footprint ≤ dim` alone.
* `powerProduct` — wire conditions and channel.
* `mxDescending` — wire conditions and channel.

⚠⚠ THIS SECTION WAS STALE and is corrected: §7–§10b of this same file went on to close the
name-generic redesign AND the whole of `gLoop3Step`.  Current state is §10c below, not this list.

For the record, the obstacle these paragraphs described — and which §7 removed — was COMPOSITION
UNDER RENAMING: `Circ.expand` inlines by TEXTUAL SUBSTITUTION, so the `powerProduct` inside
`lookupPP` is not `ppBuild` (its parameter `k` is renamed to `a`), and a limb-by-limb assembly could
not cite `ppBuild_dSafe` directly.  `AvoidsVar` + the `…On` forms fixed it.

ALSO OPEN, and of a different order:
* COHERENCE — §5.  Not closable by more of this work.
* The `gLoop4Step` / `gUnloop3Step` TWO-RAIL DIVERGENCE — `DensityStepChannels` §7.  Their guard
  reads a live data wire on this rail, and no re-indexing fixes it because `Com` has no classical
  register.  A carrier change to `BaseCom`, deliberately not attempted. -/

end FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_is_envD
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_dSafe_of_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_channel_of_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.cfg3_footprint_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.cfg4_footprint_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_channel_at_cfg3
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_hyps_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_dSafe_at_cfg3_registers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_hpp_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_dSafe_refuses_110
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_dSafe_needs_disjointness
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppRelease_aliased_fixup_violates_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppBuild_is_envD
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppBuild_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppBuild_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppBuild_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppBuild_needs_positive_width
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mxSweep_is_envD
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mxSweep_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mxSweep_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mxSweep_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mxSweep_dSafe_at_cfg3_helper
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.dSem_cannot_see_phase
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.dSem_cannot_see_controlled_phase
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.lookup_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppReleaseOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppReleaseOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppReleaseOn_subsumes_ppRelease
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppBuildOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppBuildOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.lookupOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppBuildOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ppReleaseOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.lookupOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.lookupOn_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.cxCascadeOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.cxCascadeOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.cxCascadeOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.cxCascadeOn_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mxSweepOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mxSweepOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mxSweepOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mxSweepOn_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyFirstOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyFirstOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyFirstOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyInteriorOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyInteriorOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyInteriorOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyInteriorOn_aliases_at_zero
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.finalCxCascadeOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.finalCxCascadeOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.finalCxCascadeOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasFirstRevOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasFirstRevOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasFirstRevOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasInteriorRevOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasInteriorRevOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasInteriorRevOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.fwdPropOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.fwdPropOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.fwdPropOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.fwdProp_guard_is_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.addNoCarryOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.addNoCarryOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.addNoCarryOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.modAddSubOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.modAddSubOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.modAddSubOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.modAddSubOn_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.prepMaskedPOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.prepMaskedPOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.prepMaskedPOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.condAddPNCOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.condAddPNCOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.condAddPNCOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.modAddBackOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.modAddBackOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.modAddBackOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.modAddBackOn_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop3Step_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop3StepOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop3StepOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop3StepOn_dSafe_at_cfg3
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop3StepOn_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.maskedPhaseFlipsOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.maskedPhaseFlipsOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.maskedPhaseFlipsOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ventOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ventOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ventOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyLastOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyLastOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyLastOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasLastRevOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasLastRevOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasLastRevOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyForwardOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyForwardOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyForwardOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasReverseOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasReverseOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyMeasReverseOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyCompareRawOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyCompareRawOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyCompareRawOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyCompareOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyCompareOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyCompareOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4Step_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop3Step_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4StepOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop3StepOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4StepOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop3StepOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4StepOn_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop3StepOn_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4StepOn_channel_of_bands
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop3StepOn_channel_of_bands
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4On_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4On_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4On_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.loop4_dSafe_ignores_the_table_offset
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop4On_channel_of_bands
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mzSweepOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mzSweepOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.mzSweepOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.accYSwapGOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.accYSwapGOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.accYSwapGOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ventCorrectAtOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ventCorrectAtOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.ventCorrectAtOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop3_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop3On_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop3On_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop3On_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop3_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop3On_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop3On_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop3On_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.loadConstOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.loadConstOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyAddMeasuredOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyAddMeasuredOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gidneyAddMeasuredOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.addConstMeasuredOn_shape
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.addConstMeasuredOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.addConstMeasuredOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop1_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop1On_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop1On_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop1On_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop2Step_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop2StepOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop2Step_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop2StepOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop2_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop2On_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop2_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop2On_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop2StepOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop2StepOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop2On_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop2On_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gLoop2On_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gUnloop2On_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gOnePrime_factors
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gOnePrimeOn_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gApproxModexp_splits
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gApproxModexp_not_in_fragment
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gOnePrimeOn_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gOnePrimeOn_channel
