import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Shor.ProgramAdapters.BaseComCPTP
import FormalRV.Verifier.ProofGate

/-!
# A lowered `Circ` is trace- and positivity-preserving

`BaseComCPTP` proves every `ComOK` term is a channel, and this module supplies the step from a
`Circ`: `wireOK dim off c env aenv` (every wire a statement touches is on the device and multi-qubit
gates address distinct wires) and a successful lowering give `ComOK` (`toBaseCom_comOK`). Composed
with `c_eval_trace_preserving` it gives `toBaseCom_trace_preserving`: for any program the lowering
accepts, at any layout satisfying its wire conditions, the density image preserves trace, and
positivity needs no wire condition at all. Complete positivity is not proved; of the 18
constructors, `call` and `prim` are excluded by `lowerReady` and `ctrl` is covered only with
a literal `.Rz` body, so the result applies to a whole program only after expansion. It says the
image is a channel, not which channel.

`wireOK` has the shape of `CircMzFragment.dSafe` but covers the whole language; `dSafe` cannot be
reused because it is `False` on a bare `.H`, which it only accepts inside its `isMx`/`isMxRz`
patterns. `toBaseCom_comOK` closes `call` and `prim` by absurdity from `lowerReady`, and covers `ctrl`
only through `ctrlRz_inv`, so a controlled general body is out of scope. The layout hypothesis is
needed only for the trace half. `wireOK` constrains wires, not record slots.
-/

namespace FormalRV.Shor.ProgramAdapters.CircBaseComCPTP

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Shor.ProgramAdapters.BaseComCPTP

set_option autoImplicit false

noncomputable section

/-! ## §1. The wire conditions, for the whole language -/

/-- Every wire the statement touches is on the device; multi-qubit gates address distinct wires. -/
def wireOK (dim : Nat) : Nat → Circ → VarEnv → ArrEnv → Prop
  | _,   .skip,      _,   _    => True
  | off, .X q,       env, aenv => off + q.eval env aenv < dim
  | off, .CX a b,    env, aenv =>
      off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
        ∧ a.eval env aenv ≠ b.eval env aenv
  | off, .CCX a b c, env, aenv =>
      off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim ∧ off + c.eval env aenv < dim
        ∧ a.eval env aenv ≠ b.eval env aenv ∧ a.eval env aenv ≠ c.eval env aenv
        ∧ b.eval env aenv ≠ c.eval env aenv
  | off, .H q,       env, aenv => off + q.eval env aenv < dim
  | off, .Rz q _,    env, aenv => off + q.eval env aenv < dim
  -- the outcome is written onto the (unshifted) record wire, as `toBaseCom` writes it
  | off, .measure q c, env, aenv => off + q.eval env aenv < dim ∧ c.eval env aenv < dim
  | off, .cif c b,   env, aenv => off + c.eval env aenv < dim ∧ wireOK dim off b env aenv
  | off, .ctrl q (.Rz t _), env, aenv =>
      off + q.eval env aenv < dim ∧ off + t.eval env aenv < dim
        ∧ q.eval env aenv ≠ t.eval env aenv
  | off, .embed o b, env, aenv => wireOK dim (off + o.eval env aenv) b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then wireOK dim off a env aenv else wireOK dim off b env aenv
  | off, .seq a b,   env, aenv => wireOK dim off a env aenv ∧ wireOK dim off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      ∀ k, k < hi.eval env aenv - lo.eval env aenv →
        wireOK dim off b ((v, lo.eval env aenv + k) :: env) aenv
  | off, .forRangeH v lo hi b, env, aenv =>
      ∀ k, k < hi.eval env aenv - lo.eval env aenv →
        wireOK dim off b ((v, lo.eval env aenv + k) :: env) aenv
  | off, .forRangeDown v hi b, env, aenv =>
      ∀ k, k < hi.eval env aenv → wireOK dim off b ((v, k) :: env) aenv
  -- a record parity measures each selected record wire (unshifted, as `toBaseCom` reads it).
  | off, .cifPar v n c q b, env, aenv =>
      ∀ k, k < n.eval env aenv → q.eval ((v, k) :: env) aenv = true →
        c.eval ((v, k) :: env) aenv < dim ∧ wireOK dim off b ((v, k) :: env) aenv
  | _, _, _, _ => False

/-! ## §2. The bridge -/

/-- **A lowered `Circ` is well-formed.**  Under `lowerReady` (which excludes `call`/`inv`/
    `prim` and non-`Rz` `ctrl`) and the wire conditions, the density image satisfies `ComOK` — hence
    is a channel, by `BaseComCPTP`. -/
theorem toBaseCom_comOK (dim : Nat) (aenv : ArrEnv) :
    ∀ (c : Circ), lowerReady c = true → ∀ (env : VarEnv) (off : Nat),
      wireOK dim off c env aenv →
      ∀ C : BaseCom dim, c.toBaseCom aenv dim env off = some C → ComOK C := by
  intro c
  induction c with
  | skip => intro _ _ _ _ C hC; cases hC; exact .cskip
  | X q =>
      intro _ env off hw C hC
      cases hC; exact .embedU (BaseUCom.X_well_typed _ hw)
  | CX a b =>
      intro _ env off hw C hC
      obtain ⟨h1, h2, hne⟩ := hw
      cases hC
      exact .embedU (BaseUCom.CNOT_well_typed _ _ h1 h2 (by omega))
  | CCX a b c =>
      intro _ env off hw C hC
      obtain ⟨h1, h2, h3, hab, hac, hbc⟩ := hw
      cases hC
      exact .embedU (BaseUCom.CCX_well_typed _ _ _ h1 h2 h3
        (by omega) (by omega) (by omega))
  | H q =>
      intro _ env off hw C hC
      cases hC; exact .embedU (BaseUCom.H_well_typed _ hw)
  | Rz q k =>
      intro _ env off hw C hC
      cases hC; exact .embedU (UCom.WellTyped.app1 hw)
  | measure q c =>
      intro _ env off hw C hC
      cases hC; exact .meas hw.1 (.embedU (BaseUCom.X_well_typed _ hw.2)) .cskip
  | cif cq b ih =>
      intro hlr env off hw C hC
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (lowerReady_sound dim aenv b hlr env off)
      -- the guard reads its record at the absolute index, as the lowering writes and tests it;
      -- `wireOK`'s shifted bound implies the unshifted one
      have : ((Circ.cif cq b).toBaseCom aenv dim env off)
          = some (Com.meas (cq.eval env aenv) b' Com.cskip) := by
        show (match b.toBaseCom aenv dim env off with
              | some x => some (Com.meas (cq.eval env aenv) x Com.cskip)
              | none => none) = _
        rw [hb']
      rw [this] at hC
      cases hC
      exact .meas (by have := hw.1; omega) (ih hlr env off hw.2 b' hb') .cskip
  | ctrl cq b _ =>
      intro hlr env off hw C hC
      obtain ⟨t, k, rfl⟩ := ctrlRz_inv b hlr
      obtain ⟨hq, ht, hne⟩ := hw
      cases hC
      refine .embedU (UCom.WellTyped.seq (UCom.WellTyped.app1 hq) ?_)
      refine UCom.WellTyped.seq (BaseUCom.CNOT_well_typed _ _ hq ht (by omega)) ?_
      refine UCom.WellTyped.seq (UCom.WellTyped.app1 ht) ?_
      exact UCom.WellTyped.seq (BaseUCom.CNOT_well_typed _ _ hq ht (by omega))
        (UCom.WellTyped.app1 ht)
  | embed o b ih =>
      intro hlr env off hw C hC
      exact ih hlr env (off + o.eval env aenv) hw C hC
  | ite p a b iha ihb =>
      intro hlr env off hw C hC
      have hf : lowerReady a = true ∧ lowerReady b = true := by
        have := hlr; simp only [lowerReady, Bool.and_eq_true] at this; exact this
      have hCsplit : (if p.eval env aenv then a.toBaseCom aenv dim env off
            else b.toBaseCom aenv dim env off) = some C := hC
      by_cases hp : p.eval env aenv
      · rw [ite_eq_left hp] at hCsplit
        exact iha hf.1 env off (by simpa [wireOK, hp] using! hw) C hCsplit
      · rw [ite_eq_right hp] at hCsplit
        exact ihb hf.2 env off (by simpa [wireOK, hp] using! hw) C hCsplit
  | seq a b iha ihb =>
      intro hlr env off hw C hC
      have hf : lowerReady a = true ∧ lowerReady b = true := by
        have := hlr; simp only [lowerReady, Bool.and_eq_true] at this; exact this
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (lowerReady_sound dim aenv a hf.1 env off)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (lowerReady_sound dim aenv b hf.2 env off)
      rw [toBaseCom_seq dim aenv env off a b x y hx hy] at hC
      cases hC
      exact .useq (iha hf.1 env off hw.1 x hx) (ihb hf.2 env off hw.2 y hy)
  | forRange v lo hi b ih =>
      intro hlr env off hw C hC
      have hfb : lowerReady b = true := by
        have := hlr; simp only [lowerReady] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome = true :=
        fun k => lowerReady_sound dim aenv b hfb _ off
      have hcell : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
          = some ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hs k)) :=
        fun k => (Option.some_get (hs k)).symm
      rw [toBaseCom_forRange_foldl dim aenv env off v lo hi b _ hcell] at hC
      cases hC
      exact comOK_foldl _ (List.range _) Com.cskip .cskip
        (fun k hk => ih hfb _ off (hw k (List.mem_range.mp hk)) _ (hcell k))
  | forRangeH v lo hi b ih =>
      intro hlr env off hw C hC
      have hfb : lowerReady b = true := by
        have := hlr; simp only [lowerReady] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome = true :=
        fun k => lowerReady_sound dim aenv b hfb _ off
      have hcell : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
          = some ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hs k)) :=
        fun k => (Option.some_get (hs k)).symm
      rw [toBaseCom_forRangeH_foldr dim aenv env off v lo hi b _ hcell] at hC
      cases hC
      exact comOK_foldr _ (List.range _)
        (fun k hk => ih hfb _ off (hw k (List.mem_range.mp hk)) _ (hcell k))
  | cifPar v n c q b ih =>
      intro hlr env off hw C hC
      have hlb : lowerReady b = true := by
        match b, hlr with
        | .X _, _ => rfl
        | .CX _ _, _ => rfl
        | .Rz _ _, _ => rfl
        | .ctrl _ (.Rz _ _), _ => rfl
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true :=
        fun k => Circ.toBaseCom_isSome_of_parBody aenv dim hlr _ off
      have hcell : ∀ k, b.toBaseCom aenv dim ((v, k) :: env) off
          = some ((b.toBaseCom aenv dim ((v, k) :: env) off).get (hs k)) :=
        fun k => (Option.some_get (hs k)).symm
      rw [toBaseCom_cifPar_foldl dim aenv env off v n c q b hlr _ hcell] at hC
      cases hC
      refine comOK_foldl _ (List.range _) Com.cskip .cskip (fun k hk => ?_)
      by_cases hq : q.eval ((v, k) :: env) aenv = true
      · rw [ite_eq_left hq]
        have hwk := hw k (List.mem_range.mp hk) hq
        exact .meas hwk.1 (ih hlb _ off hwk.2 _ (hcell k)) .cskip
      · rw [ite_eq_right hq]; exact .cskip
  | forRangeDown v hi b ih =>
      intro hlr env off hw C hC
      have hfb : lowerReady b = true := by
        have := hlr; simp only [lowerReady] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true :=
        fun k => lowerReady_sound dim aenv b hfb _ off
      have hcell : ∀ k, b.toBaseCom aenv dim ((v, k) :: env) off
          = some ((b.toBaseCom aenv dim ((v, k) :: env) off).get (hs k)) :=
        fun k => (Option.some_get (hs k)).symm
      rw [toBaseCom_forRangeDown_foldl dim aenv env off v hi b _ hcell] at hC
      cases hC
      refine comOK_foldl _ ((List.range _).reverse) Com.cskip .cskip (fun k hk => ?_)
      exact ih hfb _ off (hw k (List.mem_range.mp (List.mem_reverse.mp hk))) _ (hcell k)
  | call _ _ => intro hlr; exact absurd hlr (by simp [lowerReady])
  | prim _ _ => intro hlr; exact absurd hlr (by simp [lowerReady])

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCPTP.toBaseCom_comOK

/-! ## §3. The consequence — a lowered program is a channel -/

/-- **A lowered `Circ` preserves trace.**  Total probability is conserved by the whole
    program, measurements included. -/
theorem toBaseCom_trace_preserving (dim : Nat) (aenv : ArrEnv) (c : Circ)
    (hlr : lowerReady c = true) (env : VarEnv) (off : Nat)
    (hw : wireOK dim off c env aenv) (C : BaseCom dim)
    (hC : c.toBaseCom aenv dim env off = some C) (ρ : DensityMat dim) :
    Matrix.trace (c_eval C ρ) = Matrix.trace ρ :=
  c_eval_trace_preserving (toBaseCom_comOK dim aenv c hlr env off hw C hC) ρ

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComCPTP.toBaseCom_trace_preserving

end

end FormalRV.Shor.ProgramAdapters.CircBaseComCPTP
