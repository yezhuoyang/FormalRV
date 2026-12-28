import FormalRV.Examples.Lookup.GadgetSpec.ControlsAndObligations

/-!
# Lookup spec: the negative control on the Z-basis release

This part is the negative control that makes the X-basis release attributable. It keeps the earlier
program `lookupProgZRelease`, whose release is the Z-basis `Circ.mz`, and shows that
`lookupProg_is_lookupProgZRelease_with_the_coherent_release` differs from it only in the release. On
the old lowering, `oldRelease_reads_the_address` and `oldCross_block_dies` show the channel kills
the cross terms, `zRelease_channel_is_the_mixture` that the output is a rank-two mixture, and
`lookupZRelease_S_false_at_demo` and `lookupZRelease_S_false_at_a_constant_table` that
`lookup_S_ZRelease` fails at the demo table and at a constant table, so the defect is the release
and not the data.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Lookup.Spec

open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.Core.BaseCom (c_eval)
open FormalRV.Core.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open Matrix

/-! ### §10a-bis. The Z-basis release as a negative control

This section is about `lookupProgZRelease`, which differs from `lookupProg` only in the gadget it
calls: `unaryQROM`, with a Z-basis release, in place of `unaryQROMCoh`. It proves that
`lookupProgZRelease` fails the coherent load `lookupS` (§4), so the failure is due to the release.

`lookupS` is the right specification of a QROM read, because the address register is in
superposition at every call site. A specification without the cross terms (`lookup_S_classical`, §4)
would also hold of a loader that measures the address first. The release of `unaryQROMCoh` is the
one GE2021 cites for the AND-uncompute, Gidney 2018 (arXiv:1709.06648): an X-basis measurement and a
classically controlled `CZ`.

The X-basis release `H ; measure ; cif (H ; CX ; H ; X)` costs 5 Cliffords where the Z-basis
`measure ; cif (X)` costs 1, so the Clifford tally is `7` per node and `lookupCost.cliff` is
`7(2^d − 1) + 1 + Σ popcount`. The other counts, `toffoliDepth` and `maxLayerWidth ≤ 1` are the same
for both (§10b).

The proof has these steps:

1. `demoComZRelease_is_the_lowering` (`rfl`): the lowering of `lookupProgZRelease` at the demo
  point.
2. `oldRelease_reads_the_address`: after the reversible prefix, wire `1` holds the address bit.
   `dSem` occurs only as the output label of `demoPreZRelease_channel` and
   `constPreZRelease_channel`.
3. `oldCross_block_dies`: for two labels that differ on that wire, the channel sends `|g⟩⟨h|` to
   `0`.
4. `zRelease_channel_is_the_mixture`: so the output is a rank-two mixture.
5. `lookupZRelease_S_false_at_demo` and `lookupZRelease_S_false_at_a_constant_table`: so
   `lookup_S_ZRelease` is false, at the demo table and also at a constant table. -/

section ReleaseControl

open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf dRev_pair_channel
  mzChan_kills_disagreeing_blocks)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dRev dFrag dSem dSafeB dSafe_of_dSafeB
  dFrag_channel_dSem)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (mzChan)
open FormalRV.Core.BaseCom (c_eval_add c_eval_smul)

/-- `FormalRV.QParamSpec.Programs.lookup` with the Z-basis release: the same `X(ctrl)` and the same
ten arguments, calling `unaryQROM` instead of `unaryQROMCoh`. The last argument, the record base, is
not used by `unaryQROM`, whose record slot is the measured wire. It is kept equal to that of
`lookupProg`, so that the two programs differ only in the gadget name
(`lookupProg_is_lookupProgZRelease_with_the_coherent_release`). -/
def lookupProgZRelease : Circ :=
  Circ.seq (Circ.X (GExpr.var "ctrl"))
    (Circ.call "unaryQROM"
      [GExpr.var "d", GExpr.var "W", GExpr.var "addrBase", GExpr.var "ancBase",
       GExpr.var "posBase", GExpr.var "posStride", GExpr.var "ctrl", GExpr.lit 0, GExpr.lit 0,
       GExpr.add (GExpr.var "ctrl") (GExpr.lit 1)] MapExpr.idM)

/-- `lookupProg` is `lookupProgZRelease` with the gadget name `unaryQROM` replaced by
`unaryQROMCoh`, and the two are different. So every difference that the theorems below detect is due
to the release of the ancilla.

The theorem also fixes the record base.  The tenth argument is the literal `ctrl + 1` —
the program's own declared qubit width — not a free parameter.  Only this `rfl` fails if
`FormalRV/Examples/Lookup/LookupLegacy.prog` and this file disagree about it, because an unbound
`GExpr.var` evaluates to `0`. -/
theorem lookupProg_is_lookupProgZRelease_with_the_coherent_release :
    lookupProg = Circ.seq (Circ.X (GExpr.var "ctrl"))
        (Circ.call "unaryQROMCoh"
          [GExpr.var "d", GExpr.var "W", GExpr.var "addrBase", GExpr.var "ancBase",
           GExpr.var "posBase", GExpr.var "posStride", GExpr.var "ctrl", GExpr.lit 0, GExpr.lit 0,
           GExpr.add (GExpr.var "ctrl") (GExpr.lit 1)] MapExpr.idM)
      ∧ lookupProgZRelease ≠ lookupProg := by
  refine ⟨rfl, ?_⟩
  intro h
  exact absurd (congrArg (fun c => decide (c = lookupProgZRelease)) h) (by decide)

/-- The old elaborate, at the same fuel law as the shipped one. -/
def lookupElabZRelease (tbl : List Nat) (d W addrBase ancBase posBase posStride ctrl : Nat) : Circ :=
  elabAt lookupGenv (lookupAenv tbl) (6 * d + 10)
    (lookupEnv d W addrBase ancBase posBase posStride ctrl) lookupProgZRelease

/-- …and its lowering. -/
noncomputable def lookupLowerZRelease (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) : Option (BaseCom dim) :=
  (lookupElabZRelease tbl d W addrBase ancBase posBase posStride ctrl).toBaseCom
    (lookupAenv tbl) dim (lookupEnv d W addrBase ancBase posBase posStride ctrl) 0

/-- **`lookup_S` read at the old program** — the shipped `def` of §10a with `lookupProg` replaced by
`lookupProgZRelease` and nothing else changed.  `lookupS` itself is untouched: the spec is the same
object on both sides of the control. -/
def lookup_S_ZRelease (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
    (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProgZRelease).toBaseCom
      (lookupAenv tbl) dim env 0 = some C → lookupS d tbl dim env C

/-! #### The `d = 1`, `tbl = demoTbl` configuration -/

/-- The demo elaborate's reversible prefix — everything up to the release's `measure`.  Written out
rather than cited, and pinned to the elaborator by `demoPreComZRelease_is_the_lowering`.  It is the
term `FormalRV/Examples/Lookup/GadgetSpec.lean`'s own `#eval` of
`lookupElabZRelease demoTbl 1 1 0 1 2 1 3` prints, minus its last two nodes:
`X ctrl ; CCX ctrl addr anc ; (skip ; CX anc pos) ; CX ctrl anc ; (skip ; skip) ; CX ctrl anc`. -/
def demoPreZRelease : Circ :=
  Circ.seq (Circ.X (GExpr.lit 3))
    (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
      (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
        (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
          (Circ.seq (Circ.seq Circ.skip Circ.skip)
            (Circ.CX (GExpr.lit 3) (GExpr.lit 1))))))

/-- Its lowering. -/
noncomputable def demoPreComZRelease : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip Com.cskip)
            (Com.embedU (BaseUCom.CNOT 3 1))))))

/-- **The whole lowered program at the demo point.**  The last two nodes are the release, both on
wire `1 = ancBase`.

The lowering honours the record slot: `Circ.toBaseCom`'s `.measure q c` arm emits
`Com.meas q (embedU (X c)) cskip` — measure the qubit, XOR the outcome into record slot `c`.  The
release of `lookupProgZRelease` is `Circ.mz (ancBase)` = `measure 1 1 ⨾ cif 1 (X 1)`, whose record
slot is the measured wire, so both nodes are `CircMeasuredRailBridge.resetCell 5 1` and the pair is
exactly `mzChan 5 1`, the channel the refutation below is about. -/
noncomputable def demoComZRelease : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip Com.cskip)
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
              (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)
                (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)))))))

/-- **Proved — `demoComZRelease` is the canonical path's own output.**  By `rfl` on `elab → lower`,
so the refutation below is about the shipped lowering and not a transcription of it. -/
theorem demoComZRelease_is_the_lowering : lookupLowerZRelease demoTbl 5 1 1 0 1 2 1 3 = some
    demoComZRelease := rfl

/-- **Proved — and so is the prefix.** -/
theorem demoPreComZRelease_is_the_lowering :
    demoPreZRelease.toBaseCom (lookupAenv demoTbl) 5 demoEnv 0 = some demoPreComZRelease := rfl

/-- **Proved — the split is definitional.**  `c_eval` of a `useq` is composition, so the program's
channel is the release cell after the prefix's.  No associativity lemma and no re-bracketing of the
lowered term: `rfl`. -/
theorem demoComZRelease_splits (ρ : DensityMat 5) :
    c_eval demoComZRelease ρ = c_eval (mzChan 5 1) (c_eval demoPreComZRelease ρ) := by
  simp only [demoComZRelease, demoPreComZRelease, mzChan,
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell,
    FormalRV.Core.BaseCom.c_eval_useq]

/-- **Bit-level injectivity of `pureOf`, below the width.**  The contrapositive of the shipped
`RecordedRelease.pureOf_ne_of_bit`, which is why it is four lines and not a re-proof.  ⇒ a `c_eval`
equation `c_eval C (pureOf dim f) = pureOf dim φ` pins `φ` on every wire the register has, so a
statement about `φ` is a statement about the channel and not about a label function. -/
theorem pureOf_bit_eq {dim w : Nat} (hw : w < dim) {φ ψ : Nat → Bool}
    (h : pureOf dim φ = pureOf dim ψ) : φ w = ψ w := by
  cases hφ : φ w <;> cases hψ : ψ w
  · rfl
  · exact absurd h.symm
      (FormalRV.Shor.ProgramAdapters.RecordedRelease.pureOf_ne_of_bit dim w hw φ ψ hφ hψ)
  · exact absurd h
      (FormalRV.Shor.ProgramAdapters.RecordedRelease.pureOf_ne_of_bit dim w hw ψ φ hψ hφ)
  · rfl

/-- **The prefix's channel, with its output label on the right-hand side.**  `dFrag_channel_dSem`
instantiated at `demoPreZRelease` and transported along `demoPreComZRelease_is_the_lowering`.

`dSem` appears only here, as the output label of a `c_eval` equation. The statements below are about
`c_eval` and quantify over the label. -/
theorem demoPreZRelease_channel (f : Nat → Bool) :
    c_eval demoPreComZRelease (pureOf 5 f)
      = pureOf 5 (dSem (lookupAenv demoTbl) 0 demoPreZRelease demoEnv f) := by
  obtain ⟨C, hC, hd⟩ :=
    dFrag_channel_dSem 5 (by norm_num) demoPreZRelease rfl (lookupAenv demoTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCe : C = demoPreComZRelease := Option.some.inj (hC.symm.trans demoPreComZRelease_is_the_lowering)
  subst hCe
  exact hd f

/-- The measured wire holds the address bit: on the two address branches the channel of the
reversible prefix gives a basis state whose wire `1` is `false` at address `0` and `true` at address
`1`. So the `Circ.mz` measures the address. The output label `φ` is existentially quantified, and
`pureOf_bit_eq` shows that the equation determines `φ 1`. -/
theorem oldRelease_reads_the_address :
    (∃ φ : Nat → Bool, c_eval demoPreComZRelease (pureOf 5 (demoIn 0)) = pureOf 5 φ ∧ φ 1 = false)
      ∧ (∃ φ : Nat → Bool,
            c_eval demoPreComZRelease (pureOf 5 (demoIn 1)) = pureOf 5 φ ∧ φ 1 = true) :=
  ⟨⟨_, demoPreZRelease_channel (demoIn 0), rfl⟩, ⟨_, demoPreZRelease_channel (demoIn 1), rfl⟩⟩

/-- **Proved — the program annihilates every cross-branch block that disagrees on the
released wire.**  ∀ two labels `g`, `h`: if the prefix leaves them differing on wire `1`, the whole
channel sends `|g⟩⟨h|` to `0`.

Assembled from two shipped theorems, no new induction: `dRev_pair_channel` (the prefix is `dRev`,
so it carries a pair to a pair with a unit phase) and `mzChan_kills_disagreeing_blocks` (the release
cell kills a disagreeing block).  Not vacuous: `oldRelease_reads_the_address` exhibits a pair
satisfying the hypothesis, and it is the pair the coherent load is about.

The disagreement hypothesis is stated on the prefix's own `c_eval` equation — `φg`/`φh` are the
labels that equation produces, and `pureOf_bit_eq` pins them — so the statement never leaves
`elabAt → toBaseCom → c_eval`.  Equivalent to the old `dSem …  ≠ dSem …` form
(`demoPreZRelease_channel` supplies the two equations for every `g`, `h`), so nothing is weakened.
-/
theorem oldCross_block_dies (g h φg φh : Nat → Bool)
    (hg : c_eval demoPreComZRelease (pureOf 5 g) = pureOf 5 φg)
    (hh : c_eval demoPreComZRelease (pureOf 5 h) = pureOf 5 φh)
    (hne : φg 1 ≠ φh 1) :
    c_eval demoComZRelease (f_to_vec 5 g * (f_to_vec 5 h)ᴴ) = 0 := by
  rw [pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hg.symm.trans (demoPreZRelease_channel g)),
    pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hh.symm.trans (demoPreZRelease_channel h))] at hne
  obtain ⟨Cp, ω, hCp, _hmod, hEq⟩ :=
    dRev_pair_channel 5 (by norm_num) demoPreZRelease rfl (lookupAenv demoTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCpe : Cp = demoPreComZRelease := Option.some.inj (hCp.symm.trans demoPreComZRelease_is_the_lowering)
  subst hCpe
  show c_eval demoComZRelease (outerOf 5 g h) = 0
  rw [demoComZRelease_splits, hEq g h, c_eval_smul,
    mzChan_kills_disagreeing_blocks 5 1 (by norm_num) _ _ hne, smul_zero]

/-- The ideal load at address `k`, at the demo point — `lookupS`'s own `loadAt`, named. -/
def demoLoad (k : Nat) : Nat → Bool := loadAt demoTbl 1 1 0 2 1 3 k (fun _ => false)

/-- The two ideal outputs are different basis states — the address band still reads `k`.  Measured
at `dim = 5` (`funbool_to_nat` is big-endian, wire `0` most significant): `2` is `|00010⟩` = `ctrl`
alone; `22` is `|10110⟩` = `addr`, `pos`, `ctrl`.  They were `1` and `11` at `dim = 4`; the
labels did not change, the width did, and every index doubles because the record wire `4` joins the
register at the least-significant end reading `false`. -/
theorem demoLoad_indices :
    funbool_to_nat 5 (demoLoad 0) = 2 ∧ funbool_to_nat 5 (demoLoad 1) = 22 := ⟨rfl, rfl⟩

/-- **Proved — what the program actually does to the two-address superposition: it outputs
the mixture.**

On `|0,y⟩ + |1,y⟩` the channel gives `|0, y⊕T[0]⟩⟨0, y⊕T[0]| + |1, y⊕T[1]⟩⟨1, y⊕T[1]|` — the two
loaded branches with the right labels and the right weights, and with the two cross terms gone.

⇒ The gadget is not wrong about the data; it is wrong about the coherence, which is the whole
content of §4's `S`.  This is the first statement in this file that is about the program's
semantics rather than about the shape of an obligation (§11 item 5).

The diagonal half is `CircMzFragment.dFrag_channel_dSem` (the whole elaborate is `dFrag`, release
included); the off-diagonal half is `oldCross_block_dies`; linearity is `c_eval_add`. -/
theorem zRelease_channel_is_the_mixture :
    c_eval demoComZRelease (pureVec 5 (inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)))
      = pureOf 5 (demoLoad 0) + pureOf 5 (demoLoad 1) := by
  obtain ⟨C, hC, hdiag⟩ :=
    dFrag_channel_dSem 5 (by norm_num) (lookupElabZRelease demoTbl 1 1 0 1 2 1 3) rfl
      (lookupAenv demoTbl) demoEnv 0 (dSafe_of_dSafeB rfl)
  have hCe : C = demoComZRelease := Option.some.inj (hC.symm.trans demoComZRelease_is_the_lowering)
  subst hCe
  have hin : inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoIn k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have hexp : pureVec 5 (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
      = (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ)
        + (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ) := by
    show (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
        * (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have hd0 : c_eval demoComZRelease (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ)
      = pureOf 5 (demoLoad 0) := hdiag (demoIn 0)
  have hd1 : c_eval demoComZRelease (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ)
      = pureOf 5 (demoLoad 1) := hdiag (demoIn 1)
  obtain ⟨φ0, hφ0, hb0⟩ := oldRelease_reads_the_address.1
  obtain ⟨φ1, hφ1, hb1⟩ := oldRelease_reads_the_address.2
  have hc1 : c_eval demoComZRelease (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ) = 0 :=
    oldCross_block_dies _ _ φ0 φ1 hφ0 hφ1 (by simp [hb0, hb1])
  have hc2 : c_eval demoComZRelease (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ) = 0 :=
    oldCross_block_dies _ _ φ1 φ0 hφ1 hφ0 (by simp [hb0, hb1])
  rw [hin, hexp, c_eval_add, c_eval_add, c_eval_add, hd0, hd1, hc1, hc2, add_zero, zero_add]

/-- The lowering of `lookupProgZRelease` fails `lookupS` at the demo configuration. The proof
applies `lookupS` at `α ≡ 1`, the superposition of the two addresses. The right-hand side is
`pureVec` of a sum, whose `(2, 22)` entry is `1`; by `zRelease_channel_is_the_mixture` the left-hand
side is a mixture whose `(2, 22)` entry is `0`. -/
theorem lookupS_fails_with_z_release : ¬ lookupS 1 demoTbl 5 demoEnv demoComZRelease := by
  intro hS
  have hspec := hS 1 0 1 2 1 3 rfl lookupW_is_inhabited.1
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have hout : outVec demoTbl 5 1 1 0 2 1 3 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (demoLoad 0) + f_to_vec 5 (demoLoad 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoLoad k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have e := hspec (fun _ => (1:ℂ)) (fun _ => false) hclean
  rw [zRelease_channel_is_the_mixture, hout] at e
  have hentry := congrFun (congrFun e (⟨2, by norm_num⟩ : Fin (2 ^ 5)))
    (⟨22, by norm_num⟩ : Fin (2 ^ 5))
  simp only [pureOf, pureVec, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, f_to_vec_apply, demoLoad_indices.1, demoLoad_indices.2] at hentry
  norm_num at hentry

/-- **Proved — …and therefore the old program fails `lookup_S`'s own shape.**  One line, because the
work is in `lookupS_fails_with_z_release`: the old lowering at the demo point is
`demoComZRelease_is_the_lowering`, so the `∀ C` of `lookup_S_ZRelease` is instantiated at it. -/
theorem lookupZRelease_S_false_at_demo : ¬ lookup_S_ZRelease 1 demoTbl :=
  fun hS => lookupS_fails_with_z_release
    (hS 5 demoEnv lookupW_is_inhabited.2 demoComZRelease rfl)

/-- **Proved — …and therefore the family reading is false too.**  Residual (a) makes `lookupSpec` a
family indexed by `(d, tbl)`; one false member refutes the family. -/
theorem lookupZRelease_S_not_universal :
    ¬ ∀ (d : Nat) (tbl : List Nat), 1 ≤ d → tbl.length = 2 ^ d → lookup_S_ZRelease d tbl :=
  fun h => lookupZRelease_S_false_at_demo (h 1 demoTbl (le_refl 1) rfl)

/-! #### The negative control for `lookupS_recorded`

`lookupS_recorded` (§4-bis) is the record's `S` field, because `lookupS` is false for `lookupProg`.
This section shows that `lookupS_recorded` is not trivially true either: the Z-basis release fails
it at `d = 1`, at a configuration that satisfies `W` (`lookupW_is_inhabited`). The failure is in the
coherences. The output of `zRelease_channel_is_the_mixture` has a zero `(2, 22)` entry, while the
right-hand side of `lookupS_recorded` keeps that cross-address entry at weight `½`. -/

/-- The `d = 1` ideal loads at a record pattern — `lookupS_recorded`'s own `loadAt`, with record
slot `ctrl + 1 = 4` carrying bit `r`.  `demoRec 0 k` is `demoLoad k`
(`demoRec_zero_is_demoLoad`). -/
def demoRec (r k : Nat) : Nat → Bool :=
  loadAt demoTbl 1 1 0 2 1 3 k (writeAddr 4 1 r (fun _ => false))

theorem demoRec_zero_is_demoLoad (k : Nat) : demoRec 0 k = demoLoad k := by
  have h : writeAddr 4 1 0 (fun _ => false) = (fun _ => false) := by
    funext w; simp [writeAddr]
  rw [demoRec, h, demoLoad]

/-- The four labels of the `d = 1` recorded reading.  Measured at `dim = 5`: `funbool_to_nat` is
big-endian and wire `4` is its least significant bit, so the `r = 1` patterns are the `r = 0` ones
plus one.  `loadAt` never touches wire `4` — `writeAddr` writes `[0,1)`, `xorWord` writes `{2}`
and `setBit` writes `{3}` — which is the structural disjointness `LookupW.hdim` buys. -/
theorem demoRec_indices :
    funbool_to_nat 5 (demoRec 0 0) = 2 ∧ funbool_to_nat 5 (demoRec 0 1) = 22
      ∧ funbool_to_nat 5 (demoRec 1 0) = 3 ∧ funbool_to_nat 5 (demoRec 1 1) = 23 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `lookupS_recorded` is false for the lowering of `lookupProgZRelease`.

`lookupS_recorded`'s right-hand side at `α ≡ 1` is `½·|φ₀⟩⟨φ₀| + ½·|φ₁⟩⟨φ₁|`, where `φ_r` is the
two-address superposition carrying record bit `r`; its `(2, 22)` entry is `½`, because the `r = 0`
summand is exactly `pureVec (demoLoad 0 + demoLoad 1)`.  `zRelease_channel_is_the_mixture` says the
Z-basis channel outputs `|demoLoad 0⟩⟨demoLoad 0| + |demoLoad 1⟩⟨demoLoad 1|`, whose `(2, 22)`
entry is `0`.  -/
theorem lookupS_recorded_fails_with_z_release :
    ¬ lookupS_recorded 1 demoTbl 5 demoEnv demoComZRelease := by
  intro hS
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have e := hS 1 0 1 2 1 3 rfl lookupW_is_inhabited.1 (fun _ => (1:ℂ)) (fun _ => false) hclean
  rw [zRelease_channel_is_the_mixture] at e
  have hv : ∀ r : Nat,
      pureVec 5 (outVec demoTbl 5 1 1 0 2 1 3 (fun _ => (1:ℂ))
          (writeAddr (3 + 1) (2 ^ 1 - 1) r (fun _ => false)))
        = pureVec 5 (f_to_vec 5 (demoRec r 0) + f_to_vec 5 (demoRec r 1)) := by
    intro r
    congr 1
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoRec r k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  rw [show (2:Nat) ^ (2 ^ 1 - 1) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
    hv 0, hv 1] at e
  have hentry := congrFun (congrFun e (⟨2, by norm_num⟩ : Fin (2 ^ 5)))
    (⟨22, by norm_num⟩ : Fin (2 ^ 5))
  simp only [pureOf, pureVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one, f_to_vec_apply,
    demoLoad_indices.1, demoLoad_indices.2, demoRec_indices.1, demoRec_indices.2.1,
    demoRec_indices.2.2.1, demoRec_indices.2.2.2] at hentry
  norm_num at hentry

/-! #### And it is not the table's fault — the same refutation at a constant table -/

/-- `T[0] = T[1] = 1`: the loaded word does not depend on the address at all. -/
def constTbl : List Nat := [1, 1]

/-- The constant table is `W`-admissible at the same layout, so the refutation below is not
reached through a refused configuration. -/
theorem constW_is_inhabited :
    LookupW constTbl 5 1 1 0 1 2 1 3 ∧ lookupW 1 constTbl 5 demoEnv :=
  have h : LookupW constTbl 5 1 1 0 1 2 1 3 :=
    LookupW.mk (by omega) (by omega) (by norm_num [constTbl])
      (by intro k hk; interval_cases k <;> norm_num [constTbl])
      (by omega) (by omega) (by omega) (by omega) (by norm_num)
  ⟨h, ⟨1, 0, 1, 2, 1, 3, rfl, h⟩⟩

/-- The constant table's prefix — the `k = 0` leaf now emits a `CX` too, and that is the only
difference from `demoPreZRelease`. -/
def constPreZRelease : Circ :=
  Circ.seq (Circ.X (GExpr.lit 3))
    (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
      (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
        (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
          (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
            (Circ.CX (GExpr.lit 3) (GExpr.lit 1))))))

noncomputable def constPreComZRelease : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
            (Com.embedU (BaseUCom.CNOT 3 1))))))

noncomputable def constComZRelease : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
              -- same restatement as `demoComZRelease`: the first release node is now
              -- `Com.meas 1 (embedU (X 1)) cskip`, i.e. `resetCell 5 1`, not a bare collapse.
              (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)
                (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)))))))

theorem constComZRelease_is_the_lowering : lookupLowerZRelease constTbl 5 1 1 0 1 2 1 3 = some
    constComZRelease :=
  rfl

theorem constPreComZRelease_is_the_lowering :
    constPreZRelease.toBaseCom (lookupAenv constTbl) 5 demoEnv 0 = some constPreComZRelease := rfl

theorem constComZRelease_splits (ρ : DensityMat 5) :
    c_eval constComZRelease ρ = c_eval (mzChan 5 1) (c_eval constPreComZRelease ρ) := by
  simp only [constComZRelease, constPreComZRelease, mzChan,
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell,
    FormalRV.Core.BaseCom.c_eval_useq]

/-- The constant-table prefix's channel, with its output label on the RHS — the `constTbl` twin of
`demoPreZRelease_channel`, and the only `dSem` occurrence on this arm. -/
theorem constPreZRelease_channel (f : Nat → Bool) :
    c_eval constPreComZRelease (pureOf 5 f)
      = pureOf 5 (dSem (lookupAenv constTbl) 0 constPreZRelease demoEnv f) := by
  obtain ⟨C, hC, hd⟩ :=
    dFrag_channel_dSem 5 (by norm_num) constPreZRelease rfl (lookupAenv constTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCe : C = constPreComZRelease := Option.some.inj (hC.symm.trans constPreComZRelease_is_the_lowering)
  subst hCe
  exact hd f

/-- With a constant table the loaded word does not depend on the address, but the released ancilla
still holds the address bit. The statement has the form of `oldRelease_reads_the_address`. -/
theorem oldConstRelease_reads_the_address :
    (∃ φ : Nat → Bool, c_eval constPreComZRelease (pureOf 5 (demoIn 0)) = pureOf 5 φ ∧ φ 1 = false)
      ∧ (∃ φ : Nat → Bool,
            c_eval constPreComZRelease (pureOf 5 (demoIn 1)) = pureOf 5 φ ∧ φ 1 = true) :=
  ⟨⟨_, constPreZRelease_channel (demoIn 0), rfl⟩, ⟨_, constPreZRelease_channel (demoIn 1), rfl⟩⟩

theorem oldConstCross_block_dies (g h φg φh : Nat → Bool)
    (hg : c_eval constPreComZRelease (pureOf 5 g) = pureOf 5 φg)
    (hh : c_eval constPreComZRelease (pureOf 5 h) = pureOf 5 φh)
    (hne : φg 1 ≠ φh 1) :
    c_eval constComZRelease (f_to_vec 5 g * (f_to_vec 5 h)ᴴ) = 0 := by
  rw [pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hg.symm.trans (constPreZRelease_channel g)),
    pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hh.symm.trans (constPreZRelease_channel h))] at hne
  obtain ⟨Cp, ω, hCp, _hmod, hEq⟩ :=
    dRev_pair_channel 5 (by norm_num) constPreZRelease rfl (lookupAenv constTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCpe : Cp = constPreComZRelease := Option.some.inj (hCp.symm.trans constPreComZRelease_is_the_lowering)
  subst hCpe
  show c_eval constComZRelease (outerOf 5 g h) = 0
  rw [constComZRelease_splits, hEq g h, c_eval_smul,
    mzChan_kills_disagreeing_blocks 5 1 (by norm_num) _ _ hne, smul_zero]

def constLoad (k : Nat) : Nat → Bool := loadAt constTbl 1 1 0 2 1 3 k (fun _ => false)

/-- The two ideal outputs still differ — at the address wire, not at the word wire.  At `dim = 5`
their indices are `6` and `22`. -/
theorem constLoad_indices :
    funbool_to_nat 5 (constLoad 0) = 6 ∧ funbool_to_nat 5 (constLoad 1) = 22 := ⟨rfl, rfl⟩

theorem oldConstChannel_is_the_mixture :
    c_eval constComZRelease (pureVec 5 (inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)))
      = pureOf 5 (constLoad 0) + pureOf 5 (constLoad 1) := by
  obtain ⟨C, hC, hdiag⟩ :=
    dFrag_channel_dSem 5 (by norm_num) (lookupElabZRelease constTbl 1 1 0 1 2 1 3) rfl
      (lookupAenv constTbl) demoEnv 0 (dSafe_of_dSafeB rfl)
  have hCe : C = constComZRelease := Option.some.inj (hC.symm.trans constComZRelease_is_the_lowering)
  subst hCe
  have hin : inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoIn k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have hexp : pureVec 5 (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
      = (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ)
        + (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ) := by
    show (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
        * (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have hd0 : c_eval constComZRelease (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ)
      = pureOf 5 (constLoad 0) := hdiag (demoIn 0)
  have hd1 : c_eval constComZRelease (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ)
      = pureOf 5 (constLoad 1) := hdiag (demoIn 1)
  obtain ⟨φ0, hφ0, hb0⟩ := oldConstRelease_reads_the_address.1
  obtain ⟨φ1, hφ1, hb1⟩ := oldConstRelease_reads_the_address.2
  have hc1 : c_eval constComZRelease (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ) = 0 :=
    oldConstCross_block_dies _ _ φ0 φ1 hφ0 hφ1 (by simp [hb0, hb1])
  have hc2 : c_eval constComZRelease (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ) = 0 :=
    oldConstCross_block_dies _ _ φ1 φ0 hφ1 hφ0 (by simp [hb0, hb1])
  rw [hin, hexp, c_eval_add, c_eval_add, c_eval_add, hd0, hd1, hc1, hc2, add_zero, zero_add]

/-- **Proved — `S` fails even when the table is constant.**  `constTbl`'s two rows are
equal, so the loaded word carries no address information; the read is still address-dependent
because the unary ancilla is, and it is the ancilla that is measured.

⇒ The defect is the Z-basis release, not the data — and `lookupNmoves`' address-dependence is not
what makes `S` fail. -/
theorem lookupS_fails_with_z_release_const :
    ¬ lookupS 1 constTbl 5 demoEnv constComZRelease := by
  intro hS
  have hspec := hS 1 0 1 2 1 3 rfl constW_is_inhabited.1
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have hout : outVec constTbl 5 1 1 0 2 1 3 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (constLoad 0) + f_to_vec 5 (constLoad 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (constLoad k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have e := hspec (fun _ => (1:ℂ)) (fun _ => false) hclean
  rw [oldConstChannel_is_the_mixture, hout] at e
  have hentry := congrFun (congrFun e (⟨6, by norm_num⟩ : Fin (2 ^ 5)))
    (⟨22, by norm_num⟩ : Fin (2 ^ 5))
  simp only [pureOf, pureVec, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, f_to_vec_apply, constLoad_indices.1, constLoad_indices.2] at hentry
  norm_num at hentry

/-- **Proved — the old program fails `lookup_S_ZRelease` at the constant table too.** -/
theorem lookupZRelease_S_false_at_a_constant_table : ¬ lookup_S_ZRelease 1 constTbl :=
  fun hS => lookupS_fails_with_z_release_const
    (hS 5 demoEnv constW_is_inhabited.2 constComZRelease rfl)

end ReleaseControl

end FormalRV.Examples.Lookup.Spec
