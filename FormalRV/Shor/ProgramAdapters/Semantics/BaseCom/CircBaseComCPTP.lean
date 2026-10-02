/-
  FormalRV.Shor.ProgramAdapters.CircBaseComCPTP
  ═════════════════════════════════════════════
  ★★★★★★ **A LOWERED `Circ` IS A QUANTUM CHANNEL** — the bridge from wire conditions to `ComOK`.

  `BaseComCPTP` proves every `ComOK` term is a channel.  `ComOK` is a `Prop` about a `BaseCom`, so a
  caller holding a `Circ` cannot use it directly.  This module supplies the missing step:

      wireOK dim off c env aenv   →   (c.toBaseCom aenv dim env off = some C)   →   ComOK C

  `wireOK` is the ordinary "every wire this statement touches is on the device, and the multi-qubit
  gates address distinct wires" condition, read off the syntax at the caller's environment and
  offset — the same shape as `CircMzFragment.dSafe`, but for the WHOLE language rather than the
  diagonal fragment.  (`dSafe` cannot be reused: it is `False` on a bare `.H`, since it only sees
  `H` inside its `isMx`/`isMxRz` patterns.)

  ⇒ Composed with `BaseComCPTP.c_eval_trace_preserving` and `c_eval_psd_preserving`, this says: **for
  any program the lowering accepts, at any layout satisfying its wire conditions, the density image
  is trace-preserving and positivity-preserving.**

  ⚠⚠ **THREE SCOPE CORRECTIONS, from an adversarial audit of this module:**
  * NOT "CPTP" — complete positivity is proved nowhere (see `BaseComCPTP`'s header).
  * `toBaseCom_comOK` ranges over all 18 `Circ` constructors, but only **14 are proved
    substantively**: `call`/`inv`/`prim` are closed by ABSURDITY from `lowerReady`, and `ctrl` is
    covered only when its body is a literal `.Rz` (via `ctrlRz_inv`) — a controlled general body,
    which is the point of the constructor, is out of scope.
  * Because `lowerReady` rejects `.call`, this applies to **no whole frozen program** until
    `instantiate`/`expand` has run.  The sole instantiation today is one release loop
    (`Gidney2025.Release.mxDescendingBodyR`), not a program.
  * The layout hypothesis is load-bearing for the TRACE half only: `c_eval_psd_preserving` needs no
    `ComOK` and no wire condition at all.

  ## ⚠ SCOPE — this is CPTP-ness, not correctness

  It says the image IS a channel.  It says nothing about WHICH channel, and in particular nothing
  about what the program computes.  It is the hypothesis every downstream Born argument needs and
  none of them had.

  ⚠ It also does not repair the feed-forward defect: `Circ.toBaseCom` remains unfaithful wherever a
  `cif` reads a slot written under a nonzero `embed` (`CircBaseComFF` §3, proved on the frozen
  `gLoop4Step`).  A channel can be the WRONG channel.  `wireOK` constrains wires, not slots.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Shor.ProgramAdapters.BaseComCPTP
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircBaseComCPTP

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Shor.ProgramAdapters.BaseComCPTP

set_option autoImplicit false

noncomputable section

/-! ## §1. THE WIRE CONDITIONS, FOR THE WHOLE LANGUAGE -/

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
  -- ★ the outcome is written onto the (unshifted) record wire, as `toBaseCom` writes it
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
  -- ★ a record parity measures each selected record wire (unshifted, as `toBaseCom` reads it).
  | off, .cifPar v n c q b, env, aenv =>
      ∀ k, k < n.eval env aenv → q.eval ((v, k) :: env) aenv = true →
        c.eval ((v, k) :: env) aenv < dim ∧ wireOK dim off b ((v, k) :: env) aenv
  | _, _, _, _ => False

/-! ## §2. ★★★★★★ THE BRIDGE -/

/-- **★★★★★★ A LOWERED `Circ` IS WELL-FORMED.**  Under `lowerReady` (which excludes `call`/`inv`/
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
      · rw [if_pos hp] at hCsplit
        exact iha hf.1 env off (by simpa [wireOK, hp] using hw) C hCsplit
      · rw [if_neg hp] at hCsplit
        exact ihb hf.2 env off (by simpa [wireOK, hp] using hw) C hCsplit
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
      · rw [if_pos hq]
        have hwk := hw k (List.mem_range.mp hk) hq
        exact .meas hwk.1 (ih hlb _ off hwk.2 _ (hcell k)) .cskip
      · rw [if_neg hq]; exact .cskip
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

/-! ## §3. ★★★★★★ THE CONSEQUENCE — a lowered program is a channel -/

/-- **★★★★★★ A LOWERED `Circ` PRESERVES TRACE.**  Total probability is conserved by the whole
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
