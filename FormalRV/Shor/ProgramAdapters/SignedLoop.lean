import FormalRV.Shor.ProgramAdapters.SignedCircBridge
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge

/-!
# ★★★★★★ THE LOOP RULE FOR THE SIGNED RAIL — what makes it reach real gadgets

Every gadget in `Gidney2025Direct` is loops.  `Circ.toBaseCom` sends all three loop forms to a
`foldl` of `Com.useq` over `Com.cskip` (`GateLangLower.lean:126-147`), and `comUnitary`
(`SignedCircBridge`) turns that into a `foldl` of `UCom.seq` over `SKIP`.  So the one rule this
module needs is: **a fold of signed actions is a signed action**, with the signs accumulating by
XOR along the states the earlier cells produced.

That accumulation is not an analogy for the paper's vent — it is the same operation.  Gidney's
`venting_into(V)` XORs each lookup's correction into a shared table across the whole prime loop
(`detailed_example_code.py:124`, and the discharge at `:94-96`), and `SMap.comp`'s
`fun f => xor (a.sg f) (b.sg (a.pm f))` is that XOR with the address threaded through.

## The packaging

Carrying `σ` and `π` as two separate parameters made every composition lemma take four implicit
arguments and made the fold's motive unwriteable.  `SMap` bundles them, `SMap.comp` is the
composition `signed_seq` already proved, and `SignedBy u m` is `SignedBasisAction u m.sg m.pm`.
Nothing new is proved about a single gate — this is the shape that lets the induction run.

## ⚠ Scope

Unitary only, like its parent.  A loop whose body contains a measured release is NOT covered:
`comUnitary` refuses it (`comUnitary_refuses_measurement`), by design.  `mxDescending` is such a
loop, and it goes through `SignedRelease` per cell instead.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open Matrix

set_option autoImplicit false

/-! ## §1. SIGNED MAPS, BUNDLED -/

/-- A signed basis map: the permutation `pm` (what `dSem` records) together with the sign `sg`
(what `dSem` discards). -/
structure SMap where
  sg : (Nat → Bool) → Bool
  pm : (Nat → Bool) → (Nat → Bool)

/-- Composition, `a` first.  The sign is the XOR of the two, the second read at the state the first
produced — the paper's vent accumulation. -/
def SMap.comp (a b : SMap) : SMap :=
  ⟨fun f => xor (a.sg f) (b.sg (a.pm f)), fun f => b.pm (a.pm f)⟩

/-- The identity signed map. -/
def SMap.id : SMap := ⟨fun _ => false, fun f => f⟩

@[simp] theorem SMap.comp_id_left (m : SMap) : SMap.id.comp m = m := by
  cases m; simp [SMap.comp, SMap.id]

/-- `SignedBasisAction`, bundled. -/
def SignedBy {dim : Nat} (u : BaseUCom dim) (m : SMap) : Prop :=
  SignedBasisAction u m.sg m.pm

theorem signedBy_seq {dim : Nat} {u₁ u₂ : BaseUCom dim} {m₁ m₂ : SMap}
    (h₁ : SignedBy u₁ m₁) (h₂ : SignedBy u₂ m₂) :
    SignedBy (UCom.seq u₁ u₂) (m₁.comp m₂) :=
  signed_seq h₁ h₂

/-- `SKIP` is the identity signed map.  Needs `0 < dim` because `uc_eval SKIP = 1` does. -/
theorem signedBy_skip {dim : Nat} (hd : 0 < dim) :
    SignedBy (BaseUCom.SKIP : BaseUCom dim) SMap.id := by
  intro f
  rw [uc_eval_SKIP_eq_one hd]
  simp [SMap.id, sgn]

/-! ## §2. ★★★★★★ THE FOLD RULE

This is the shape `Circ.toBaseCom` produces for `forRange`, `forRangeH` and `forRangeDown` alike:
a left fold of `useq` over `cskip`.  Proving it once covers all three. -/

theorem signedBy_foldl {dim : Nat} (U : Nat → BaseUCom dim) (M : Nat → SMap)
    (h : ∀ k, SignedBy (U k) (M k)) :
    ∀ (l : List Nat) (u₀ : BaseUCom dim) (m₀ : SMap), SignedBy u₀ m₀ →
      SignedBy (l.foldl (fun acc k => UCom.seq acc (U k)) u₀)
        (l.foldl (fun acc k => acc.comp (M k)) m₀) := by
  intro l
  induction l with
  | nil => intro u₀ m₀ h₀; exact h₀
  | cons k ks ih =>
      intro u₀ m₀ h₀
      exact ih (UCom.seq u₀ (U k)) (m₀.comp (M k)) (signedBy_seq h₀ (h k))

/-- The form a loop actually has: the fold starts at `SKIP` / `SMap.id`. -/
theorem signedBy_loop {dim : Nat} (hd : 0 < dim) (U : Nat → BaseUCom dim) (M : Nat → SMap)
    (h : ∀ k, SignedBy (U k) (M k)) (l : List Nat) :
    SignedBy (l.foldl (fun acc k => UCom.seq acc (U k)) BaseUCom.SKIP)
      (l.foldl (fun acc k => acc.comp (M k)) SMap.id) :=
  signedBy_foldl U M h l _ _ (signedBy_skip hd)

/-! ## §3. PHASE-CLEANLINESS OF A FOLD

A loop is phase-clean on a support when each cell is clean at the state the earlier cells left.
This is the induction a stage theorem runs, and it is where the vent's per-cell obligations add up
to the program-level one. -/

/-- **★★★★★ A LOOP OF SIGN-FREE CELLS IS SIGN-FREE.**

Every REVERSIBLE gadget is of this shape — `cxCascade`, the adders, the lookup cascades — because
`X`, `CNOT` and `CCX` all carry `σ = fun _ => false` (§2 of `SignedBasisAction`).  So this is the
rule that discharges phase-cleanliness for the bulk of the 41 gadgets.

⚠ It does NOT cover a loop containing a `Z`, i.e. the vent's own phaseup: there the cell's sign is
genuinely non-trivial and cleanliness holds only against the RUNNING state, not unconditionally.
`signedBy_z_loop_sign_fires` below is the witness that the two cases really are different, and the
running-state rule is not yet built. -/
theorem foldl_comp_sg_false_of_cells (M : Nat → SMap) (hM : ∀ k g, (M k).sg g = false) :
    ∀ (l : List Nat) (m₀ : SMap) (f : Nat → Bool), m₀.sg f = false →
      (l.foldl (fun acc k => acc.comp (M k)) m₀).sg f = false := by
  intro l
  induction l with
  | nil => intro m₀ f h₀; exact h₀
  | cons k ks ih =>
      intro m₀ f h₀
      refine ih (m₀.comp (M k)) f ?_
      show xor (m₀.sg f) ((M k).sg (m₀.pm f)) = false
      rw [h₀, hM k (m₀.pm f)]
      rfl

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: a loop of `CNOT`s — the shape of `cxCascade`, the gadget every lookup begins with —
has a signed action, with sign identically `false`. -/
theorem signedBy_cnot_loop {dim : Nat} (hd : 0 < dim) (cb cs tb ts : Nat)
    (hwire : ∀ k, cb + cs * k < dim ∧ tb + ts * k < dim ∧ cb + cs * k ≠ tb + ts * k)
    (l : List Nat) :
    SignedBy (l.foldl (fun acc k => UCom.seq acc (BaseUCom.CNOT (cb + cs * k) (tb + ts * k)))
        (BaseUCom.SKIP : BaseUCom dim))
      (l.foldl (fun acc k =>
        acc.comp ⟨fun _ => false,
          fun f => update f (tb + ts * k) (xor (f (tb + ts * k)) (f (cb + cs * k)))⟩) SMap.id) :=
  signedBy_loop hd
    (fun k => BaseUCom.CNOT (cb + cs * k) (tb + ts * k))
    (fun k => ⟨fun _ => false,
      fun f => update f (tb + ts * k) (xor (f (tb + ts * k)) (f (cb + cs * k)))⟩)
    (fun k => signed_CNOT dim (cb + cs * k) (tb + ts * k)
      (hwire k).1 (hwire k).2.1 (hwire k).2.2) l

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL — the fold's sign is NOT constantly false.**

A loop of `Z`s accumulates a real sign: at `l = [n]` the composite sign is `f n`, which fires on any
state with wire `n` set.  So `foldl_comp_sg_false_of_cells`'s sign-free hypothesis carries weight — drop it
and the conclusion is simply untrue. -/
theorem signedBy_z_loop_sign_fires (n : Nat) (f : Nat → Bool) (hf : f n = true) :
    (([n] : List Nat).foldl (fun acc k => acc.comp ⟨fun g => g k, fun g => g⟩) SMap.id).sg f
      = true := by
  simpa [SMap.comp, SMap.id] using hf

/-! ## §5. ★★★★★★ THE ANCHOR — a lowered `Circ` LOOP, with its signed action

Everything above is about `BaseUCom` folds.  This section ties them to the `Circ` the frozen program
is written in, and it is the rail's first genuine contact with program text.

⚠ REUSE, NOT REDERIVATION.  The `toBaseCom` fold calculus already exists and is used as-is:
`CircBaseComBridge.toBaseCom_forRange_foldl` (`:171`) characterises a `forRange`'s lowering as a
`Com.useq` fold, with siblings for `forRangeDown` (`:233`) and `forRangeH` (`:253`).  The only new
step is `comUnitary_foldl_useq_embedU`, which carries that fold through the extractor.

⚠ WHY `straightLine_collapses` (`CircBaseComGateFragment.lean:708`) DOES NOT ALREADY DO THIS.  It
collapses a straight-line `Circ` to `Com.embedU (Gate.toUCom …)` — through `Gate`, which is
`{I, X, CX, CCX, seq}` and **has no Z**.  `Circ.toGate?` is therefore `none` on `.Rz`
(`GateLangLower.lean:112-118` says so in as many words), so that route cannot carry a phase at all,
which is precisely the content this rail exists to keep.  The two are complementary, not duplicates. -/

/-- The extractor commutes with the `useq` fold that every loop lowers to. -/
theorem comUnitary_foldl_useq_embedU {dim : Nat} (cellU : Nat → BaseUCom dim) :
    ∀ (l : List Nat) (c₀ : BaseCom dim) (u₀ : BaseUCom dim), comUnitary c₀ = some u₀ →
      comUnitary (l.foldl (fun a k => Com.useq a (Com.embedU (cellU k))) c₀)
        = some (l.foldl (fun a k => UCom.seq a (cellU k)) u₀) := by
  intro l
  induction l with
  | nil => intro c₀ u₀ h; exact h
  | cons k ks ih =>
      intro c₀ u₀ h
      refine ih (Com.useq c₀ (Com.embedU (cellU k))) (UCom.seq u₀ (cellU k)) ?_
      simp only [comUnitary, h, comUnitary_embedU]

/-- **★★★★★★ A `forRange` WHOSE BODY IS A SINGLE UNITARY LOWERS TO A `BaseUCom` FOLD.**

This is the anchor: it turns `LowersToUnitary` — the `Circ`-level hypothesis of
`circ_preparesMaskedState` — into a fact about any loop gadget whose cell lowers to one `embedU`. -/
theorem lowersToUnitary_forRange {dim : Nat} (aenv : FormalRV.Shor.Program.GateLang.ArrEnv)
    (env : FormalRV.Shor.Program.GateLang.VarEnv) (off : Nat)
    (v : String) (lo hi : FormalRV.Shor.Program.GateLang.GExpr)
    (b : FormalRV.Shor.Program.GateLang.Circ) (cellU : Nat → BaseUCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
      = some (Com.embedU (cellU k))) :
    LowersToUnitary aenv dim (FormalRV.Shor.Program.GateLang.Circ.forRange v lo hi b) env off
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun a k => UCom.seq a (cellU k)) BaseUCom.SKIP) := by
  unfold LowersToUnitary
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
        dim aenv env off v lo hi b (fun k => Com.embedU (cellU k)) hbody]
  exact comUnitary_foldl_useq_embedU cellU _ Com.cskip BaseUCom.SKIP rfl

/-- **★★★★★★ THE FIRST REAL GADGET, AS PROGRAM TEXT.**

The strided CX cascade — `cxCascade`'s body shape, the prefix of every windowed lookup in the paper
— lowered from `Circ`, with its composite unitary AND its signed action.  The sign is identically
`false`: a cascade moves bits and contributes no phase, which is what the vent bookkeeping needs of
it.  Combined with `circ_preparesMaskedState`, this discharges `hlow` and `hsig` for this shape. -/
theorem cxCascadeShape_lowers_signed {dim : Nat} (hd : 0 < dim)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv)
    (env : FormalRV.Shor.Program.GateLang.VarEnv) (off : Nat)
    (v : String) (lo hi cB cS tB tS : FormalRV.Shor.Program.GateLang.GExpr)
    (ctl tgt : Nat → Nat)
    (hctl : ∀ k, off + (FormalRV.Shor.Program.GateLang.GExpr.add cB
        (FormalRV.Shor.Program.GateLang.GExpr.mul cS
          (FormalRV.Shor.Program.GateLang.GExpr.var v))).eval
            ((v, lo.eval env aenv + k) :: env) aenv = ctl k)
    (htgt : ∀ k, off + (FormalRV.Shor.Program.GateLang.GExpr.add tB
        (FormalRV.Shor.Program.GateLang.GExpr.mul tS
          (FormalRV.Shor.Program.GateLang.GExpr.var v))).eval
            ((v, lo.eval env aenv + k) :: env) aenv = tgt k)
    (hwire : ∀ k, ctl k < dim ∧ tgt k < dim ∧ ctl k ≠ tgt k) :
    LowersToUnitary aenv dim
        (FormalRV.Shor.Program.GateLang.Circ.forRange v lo hi
          (FormalRV.Shor.Program.GateLang.Circ.CX
            (FormalRV.Shor.Program.GateLang.GExpr.add cB
              (FormalRV.Shor.Program.GateLang.GExpr.mul cS
                (FormalRV.Shor.Program.GateLang.GExpr.var v)))
            (FormalRV.Shor.Program.GateLang.GExpr.add tB
              (FormalRV.Shor.Program.GateLang.GExpr.mul tS
                (FormalRV.Shor.Program.GateLang.GExpr.var v))))) env off
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => UCom.seq a (BaseUCom.CNOT (ctl k) (tgt k))) BaseUCom.SKIP)
      ∧ SignedBy ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => UCom.seq a (BaseUCom.CNOT (ctl k) (tgt k))) (BaseUCom.SKIP : BaseUCom dim))
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => a.comp ⟨fun _ => false,
            fun f => update f (tgt k) (xor (f (tgt k)) (f (ctl k)))⟩) SMap.id) := by
  refine ⟨lowersToUnitary_forRange aenv env off v lo hi _
      (fun k => BaseUCom.CNOT (ctl k) (tgt k)) (fun k => ?_), ?_⟩
  · show some (Com.embedU (BaseUCom.CNOT _ _)) = _
    rw [hctl k, htgt k]
  · exact signedBy_loop hd
      (fun k => BaseUCom.CNOT (ctl k) (tgt k))
      (fun k => ⟨fun _ => false, fun f => update f (tgt k) (xor (f (tgt k)) (f (ctl k)))⟩)
      (fun k => signed_CNOT dim (ctl k) (tgt k) (hwire k).1 (hwire k).2.1 (hwire k).2.2) _

#verify_clean comUnitary_foldl_useq_embedU
#verify_clean lowersToUnitary_forRange
#verify_clean cxCascadeShape_lowers_signed
#verify_clean signedBy_seq
#verify_clean signedBy_skip
#verify_clean signedBy_foldl
#verify_clean signedBy_loop
#verify_clean foldl_comp_sg_false_of_cells
#verify_clean signedBy_cnot_loop
#verify_clean signedBy_z_loop_sign_fires

end FormalRV.Shor.ProgramAdapters.SignedBasis
