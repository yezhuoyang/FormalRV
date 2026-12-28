import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.DensityChannel

/-!
# The phase layer inside the fragment, the controls and two examples

The phase language lies inside the measured fragment (`dPhase_dFrag`, `pSafe_dSafe`). The controls
show which circuits `dFrag` accepts and refuses (`dFrag_mz`, `dFrag_refuses_crossed_peephole`,
`dFrag_accepts_cif`, `dFrag_refuses_h`). Two small composites run the channel theorem
(`demoGadget_channel`, `demoMxRzGadget_channel`). -/

namespace FormalRV.Shor.ProgramAdapters.CircMzFragment

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.CircGateBridge
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.Shor.EGateShift
open FormalRV.Arithmetic
open FormalRV.Arithmetic (shiftGate)
open scoped Matrix

set_option autoImplicit false

/-! ## §9. The phase layer sits inside the fragment

The language of §2 embeds in the fragment. The proofs in §8 do not use these facts. -/

/-- A phase circuit is in the measured fragment. -/
theorem dPhase_dFrag : ∀ c : Circ, dPhase c = true → dFrag c = true := by
  intro c
  induction c with
  | skip => intro _; rfl
  | Rz _ _ => intro _; rfl
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro _; rfl
      all_goals intro h; exact absurd h (by simp [dPhase])
  | seq a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
        || (match isMxRz (Circ.seq a b) with | some (_, P) => dPhase P | none => false)
        || (dFrag a && dFrag b)) = true
      rw [iha h'.1, ihb h'.2]
      simp
  | ite _ x y ihx ihy =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show (dFrag x && dFrag y) = true
      rw [ihx h'.1, ihy h'.2]; rfl
  | forRange _ _ _ b ih => intro h; exact ih h
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro h; exact absurd h (by simp [dPhase])

/-- The wire conditions of a phase circuit imply those of the fragment. -/
theorem pSafe_dSafe (dim : Nat) : ∀ (c : Circ), dPhase c = true →
    ∀ (aenv : ArrEnv) (env : VarEnv) (off : Nat),
      pSafe dim off c env aenv → dSafe dim off c env aenv := by
  intro c
  induction c with
  | skip => intro _ _ _ _ h; exact h
  | Rz _ _ => intro _ _ _ _ h; exact h
  | ctrl _ bb _ =>
      cases bb
      case Rz _ _ => intro _ _ _ _ h; exact h
      all_goals intro hp; exact absurd hp (by simp [dPhase])
  | seq a b iha ihb =>
      intro hp aenv env off hs
      have hp' := Bool.and_eq_true .. |>.mp hp
      obtain ⟨hsa, hsb⟩ : pSafe dim off a env aenv ∧ pSafe dim off b env aenv := hs
      have hmz : isMz (Circ.seq a b) = none := by
        cases a with
        | measure _ _ => exact absurd hp'.1 (by simp [dPhase])
        | _ => rfl
      have hmx : isMx (Circ.seq a b) = none := by
        cases a with
        | H _ => exact absurd hp'.1 (by simp [dPhase])
        | _ => rfl
      have hmxrz : isMxRz (Circ.seq a b) = none := by
        cases a with
        | H _ => exact absurd hp'.1 (by simp [dPhase])
        | _ => rfl
      show (match isMz (Circ.seq a b) with
            | some q => off = 0 ∧ off + q.eval env aenv < dim
            | none =>
              match isMx (Circ.seq a b) with
              | some q => off = 0 ∧ off + q.eval env aenv < dim
              | none =>
                match isMxRz (Circ.seq a b) with
                | some (q, P) => off = 0 ∧ off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
                | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv)
      rw [hmz, hmx, hmxrz]
      exact ⟨iha hp'.1 aenv env off hsa, ihb hp'.2 aenv env off hsb⟩
  | ite p x y ihx ihy =>
      intro hp aenv env off hs
      have hp' := Bool.and_eq_true .. |>.mp hp
      have hs' : (if p.eval env aenv then pSafe dim off x env aenv
                  else pSafe dim off y env aenv) := hs
      show (if p.eval env aenv then dSafe dim off x env aenv else dSafe dim off y env aenv)
      by_cases hpe : p.eval env aenv = true
      · rw [ite_eq_left hpe] at hs' ⊢; exact ihx hp'.1 aenv env off hs'
      · simp only [Bool.not_eq_true] at hpe
        rw [hpe] at hs' ⊢
        simp only [Bool.false_eq_true, ite_false] at hs' ⊢
        exact ihy hp'.2 aenv env off hs'
  | forRange v lo hi b ih =>
      intro hp aenv env off hs
      obtain ⟨hd0, hcell⟩ := hs
      exact ⟨hd0, fun k hk => ih hp aenv _ off (hcell k hk)⟩
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro hp; exact absurd hp (by simp [dPhase])

/-- `dSem` sends a phase circuit to the identity — it erases every rotation. -/
theorem dPhase_dSem_id : ∀ c : Circ, dPhase c = true →
    ∀ (env : VarEnv) (aenv : ArrEnv) (off : Nat) (f : Nat → Bool),
      dSem aenv off c env f = f := by
  intro c
  induction c with
  | skip => intro _ env aenv off f; rfl
  | Rz _ _ => intro _ env aenv off f; rfl
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro _ env aenv off f; rfl
      all_goals intro h; exact absurd h (by simp [dPhase])
  | seq a b iha ihb =>
      intro h env aenv off f
      have h' := Bool.and_eq_true .. |>.mp h
      have hmz : isMz (Circ.seq a b) = none := by
        cases a with
        | measure _ _ => exact absurd h'.1 (by simp [dPhase])
        | _ => rfl
      have hmx : isMx (Circ.seq a b) = none := by
        cases a with
        | H _ => exact absurd h'.1 (by simp [dPhase])
        | _ => rfl
      have hmxrz : isMxRz (Circ.seq a b) = none := by
        cases a with
        | H _ => exact absurd h'.1 (by simp [dPhase])
        | _ => rfl
      rw [dSem_seq_none aenv env off hmz hmx hmxrz f, iha h'.1 env aenv off f,
        ihb h'.2 env aenv off f]
  | ite p x y ihx ihy =>
      intro h env aenv off f
      have h' := Bool.and_eq_true .. |>.mp h
      show (if p.eval env aenv then dSem aenv off x env f else dSem aenv off y env f) = f
      by_cases hp : p.eval env aenv = true
      · rw [ite_eq_left hp]; exact ihx h'.1 env aenv off f
      · simp only [Bool.not_eq_true] at hp
        rw [hp]; simp only [Bool.false_eq_true, ite_false]; exact ihy h'.2 env aenv off f
  | forRange v lo hi b ih =>
      intro h env aenv off f
      show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun g k => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) f = f
      have hstep : ∀ (k : Nat) (g : Nat → Bool),
          dSem aenv off b ((v, lo.eval env aenv + k) :: env) g = g :=
        fun k g => ih h _ aenv off g
      have hall : ∀ (l : List Nat) (g : Nat → Bool),
          l.foldl (fun g k => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) g = g := by
        intro l
        induction l with
        | nil => intro g; rfl
        | cons k ks ihl =>
            intro g
            show ks.foldl _ (dSem aenv off b _ g) = g
            rw [hstep k g]; exact ihl g
      exact hall _ _
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro h; exact absurd h (by simp [dPhase])

/-- **A phase sub-circuit's channel, via the fragment.**  The statement of §4c again, as a corollary
of §8. It is about basis states only. -/
theorem dPhase_channel_id (dim : Nat) (hd : 0 < dim) (c : Circ) (hp : dPhase c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hs : pSafe dim off c env aenv) :
    ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f) = pureOf dim f := by
  obtain ⟨C, hC, hv⟩ := dFrag_channel_dSem dim hd c (dPhase_dFrag c hp) aenv env off
    (pSafe_dSafe dim c hp aenv env off hs)
  exact ⟨C, hC, fun f => by rw [hv f, dPhase_dSem_id c hp env aenv off f]⟩

/-! ## §10. What the fragment accepts and refuses -/

/-- The Z-basis release cell is in the fragment, at every wire expression. -/
theorem dFrag_mz (q : GExpr) : dFrag (Circ.mz q) = true := by
  show ((isMz (Circ.mz q)).isSome || (isMx (Circ.mz q)).isSome
    || (match isMxRz (Circ.mz q) with | some (_, P) => dPhase P | none => false)
    || (dFrag (Circ.measure q q) && dFrag (Circ.cif q (Circ.X q)))) = true
  rw [isMz_mz]
  rfl

/-- The wire condition of the Z-basis cell.

`off = 0` is part of the obligation, because the release uses its qubit's index as its record slot
and the lowering does not shift record slots (see `dSafe`). -/
theorem dSafe_mz (dim off : Nat) (q : GExpr) (env : VarEnv) (aenv : ArrEnv) (hoff : off = 0)
    (h : off + q.eval env aenv < dim) : dSafe dim off (Circ.mz q) env aenv := by
  show (match isMz (Circ.mz q) with
        | some r => off = 0 ∧ off + r.eval env aenv < dim
        | none => _)
  rw [isMz_mz]
  exact ⟨hoff, h⟩

/-- The X-basis release cell is in the fragment, at every wire expression. -/
theorem dFrag_mx (q : GExpr) : dFrag (Circ.seq (Circ.H q) (Circ.mz q)) = true := by
  show ((isMz (Circ.seq (Circ.H q) (Circ.mz q))).isSome
    || (isMx (Circ.seq (Circ.H q) (Circ.mz q))).isSome
    || (match isMxRz (Circ.seq (Circ.H q) (Circ.mz q)) with
        | some (_, P) => dPhase P | none => false)
    || (dFrag (Circ.H q) && dFrag (Circ.mz q))) = true
  rw [isMx_mx]
  rfl

/-- The wire condition of the X-basis cell. At `off ≠ 0` the output of the cell is a mixture (§6c,
item 2). -/
theorem dSafe_mx (dim off : Nat) (q : GExpr) (env : VarEnv) (aenv : ArrEnv) (hoff : off = 0)
    (h : off + q.eval env aenv < dim) :
    dSafe dim off (Circ.seq (Circ.H q) (Circ.mz q)) env aenv := by
  show (match isMz (Circ.seq (Circ.H q) (Circ.mz q)) with
        | some r => off = 0 ∧ off + r.eval env aenv < dim
        | none =>
          match isMx (Circ.seq (Circ.H q) (Circ.mz q)) with
          | some r => off = 0 ∧ off + r.eval env aenv < dim
          | none => _)
  rw [show isMz (Circ.seq (Circ.H q) (Circ.mz q)) = none from rfl, isMx_mx]
  exact ⟨hoff, h⟩

/-- The paper's `mx_rz` cell is in the fragment, at every wire expression and every phase fixup.
`mzPeep?`, and hence `toEGate`, does not recognise it. -/
theorem dFrag_mxRz (q : GExpr) (P : Circ) (hP : dPhase P = true) :
    dFrag (mxRzCell q P) = true := by
  show ((isMz (mxRzCell q P)).isSome || (isMx (mxRzCell q P)).isSome
    || (match isMxRz (mxRzCell q P) with | some (_, R) => dPhase R | none => false)
    || (dFrag (Circ.H q) && dFrag (Circ.seq (Circ.measure q q)
          (Circ.cif q (Circ.seq P (Circ.X q)))))) = true
  rw [isMz_none_of_mxRzCell, isMx_none_of_mxRzCell, isMxRz_mxRzCell]
  simp [hP]

/-- The wire condition of the `mx_rz` cell, with `off = 0` for the reason in §6c, item 2. -/
theorem dSafe_mxRz (dim off : Nat) (q : GExpr) (P : Circ) (env : VarEnv) (aenv : ArrEnv)
    (hoff : off = 0) (h : off + q.eval env aenv < dim) (hPs : pSafe dim off P env aenv) :
    dSafe dim off (mxRzCell q P) env aenv := by
  show (match isMz (mxRzCell q P) with
        | some r => off = 0 ∧ off + r.eval env aenv < dim
        | none =>
          match isMx (mxRzCell q P) with
          | some r => off = 0 ∧ off + r.eval env aenv < dim
          | none =>
            match isMxRz (mxRzCell q P) with
            | some (r, R) => off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
            | none => _)
  rw [isMz_none_of_mxRzCell, isMx_none_of_mxRzCell, isMxRz_mxRzCell]
  exact ⟨hoff, h, hPs⟩

/-- A measure-and-reset whose record slot differs from the measured wire is in `mzFragment` and not
in `dFrag`. `mzPeep?` accepts it, because `Circ.denote` keeps the record outside the qubits. In the
density semantics the record slot is a wire, which this circuit also writes, so clearing wire 0 does
not describe its action. -/
theorem dFrag_refuses_crossed_peephole :
    mzFragment (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
      (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0)))) = true
    ∧ dFrag (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
      (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0)))) = false :=
  ⟨rfl, rfl⟩

/-- `isMxRz` accepts the `mx_rz` cell and refuses the same term when the conditional reads wire 1
and the measurement writes wire 0. -/
theorem isMxRz_refuses_crossed_cell :
    isMxRz (mxRzCell (GExpr.lit 0) (Circ.CZ (GExpr.lit 2) (GExpr.lit 3)))
        = some ((GExpr.lit 0), Circ.CZ (GExpr.lit 2) (GExpr.lit 3))
    ∧ isMxRz (Circ.seq (Circ.H (GExpr.lit 0))
      (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 0))
        (Circ.cif (GExpr.lit 1)
          (Circ.seq (Circ.CZ (GExpr.lit 2) (GExpr.lit 3)) (Circ.X (GExpr.lit 0)))))) = none :=
  ⟨isMxRz_mxRzCell _ _, rfl⟩

/-- A `cif` whose body is a phase is in the fragment, and so is a `cif` whose body moves amplitude
(`X`, `CX`). -/
theorem dFrag_accepts_cif :
    dFrag (Circ.cif (GExpr.lit 5) (Circ.CZ (GExpr.lit 0) (GExpr.lit 1))) = true
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.X (GExpr.lit 0))) = true
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))) = true :=
  ⟨rfl, rfl, rfl⟩

/-- A `cif` whose body is outside the fragment is refused: here an `H`, a `call` and a bare
`measure`. -/
theorem dFrag_refuses_cif_with_bad_body :
    dFrag (Circ.cif (GExpr.lit 5) (Circ.H (GExpr.lit 0))) = false
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.call "anything" [] MapExpr.idM)) = false
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.measure (GExpr.lit 0) (GExpr.lit 0))) = false :=
  ⟨rfl, rfl, rfl⟩

/-- `dSafe` bounds the guard wire of a conditional: a `cif` that reads wire 5 of a 4-qubit device is
refused. -/
theorem dSafe_cif_bounds_the_guard_wire :
    ¬ dSafe 4 0 (Circ.cif (GExpr.lit 5) (Circ.X (GExpr.lit 0))) [] [] := by
  rintro ⟨h, -⟩
  have h5 : (5 : Nat) < 4 := h
  omega

/-- `Circ.Rz` is in the fragment. `dSem` erases it, which is sound on basis states (§4b). -/
theorem dFrag_accepts_rz : dFrag (Circ.Rz (GExpr.lit 0) (GExpr.lit 1)) = true := rfl

/-- A bare `.H`, outside a recognised X-basis cell, is refused. -/
theorem dFrag_refuses_h : dFrag (Circ.H (GExpr.lit 0)) = false := rfl

/-- `forRangeH` is not in the fragment. -/
theorem dFrag_refuses_forRangeH :
    dFrag (Circ.forRangeH "k" (GExpr.lit 0) (GExpr.lit 3) (Circ.X (GExpr.lit 0))) = false := rfl

/-- Two members of `dPhase`: a two-gate phase network, and a loop over a conditional `CZ`, the shape
of `maskedPhaseFlips`. -/
theorem dPhase_inhabited :
    dPhase (Circ.seq (Circ.Rz (GExpr.lit 0) (GExpr.lit 2))
      (Circ.ctrl (GExpr.lit 0) (Circ.Rz (GExpr.lit 1) (GExpr.lit 3)))) = true
    ∧ dPhase (Circ.forRange "mL" (GExpr.lit 0) (GExpr.lit 4)
        (Circ.ite (GPred.testBit (GExpr.lit 3) (GExpr.lit 1))
          (Circ.CZ (GExpr.lit 0) (GExpr.lit 1)) Circ.skip)) = true :=
  ⟨rfl, rfl⟩

/-- `dPhase` refuses `X`, which moves amplitude between basis states. -/
theorem dPhase_refuses_x : dPhase (Circ.X (GExpr.lit 0)) = false := rfl

theorem dPhase_refuses_h : dPhase (Circ.H (GExpr.lit 0)) = false := rfl

/-! ## §11. Two small composites

`demoGadget` is a reversible gate followed by a loop of release cells, inside an `embed`.
`demoMxRzGadget` is a `forRangeDown` of `mx_rz` cells. The channel theorem of §8 applies to both. -/

/-- A `CX` followed by a release loop over a stride-2 band, inside an `embed`. -/
def demoGadget : Circ :=
  Circ.embed (GExpr.var "base")
    (Circ.seq (Circ.CX (GExpr.lit 0) (GExpr.lit 1))
      (Circ.forRange "k" (GExpr.lit 0) (GExpr.lit 3)
        (Circ.mz (GExpr.mul (GExpr.lit 2) (GExpr.var "k")))))

theorem demoGadget_dFrag : dFrag demoGadget = true := by
  show (dFrag (Circ.CX (GExpr.lit 0) (GExpr.lit 1))
    && dFrag (Circ.mz (GExpr.mul (GExpr.lit 2) (GExpr.var "k")))) = true
  rw [dFrag_mz]
  rfl

/-- **The wire conditions hold with the band at base 0.**

    They fail at any other base. The lowering does not shift the record index by `off`, so inside
    `embed 8` the cell measures qubit `8 + q` and writes record slot `q`, which are different wires.
    This is the hypothesis `hoff : off = 0` of `dSafe_mz`. A release that can be placed at any
    offset is `Circ.mzInto q rec` (`CircMeasuredRailBridge.mzInto_channel_pureOf`). -/
theorem demoGadget_dSafe : dSafe 32 0 demoGadget [("base", 0)] [] := by
  show dSafe 32 (0 + 0) (Circ.seq (Circ.CX (GExpr.lit 0) (GExpr.lit 1))
      (Circ.forRange "k" (GExpr.lit 0) (GExpr.lit 3)
        (Circ.mz (GExpr.mul (GExpr.lit 2) (GExpr.var "k"))))) [("base", 0)] []
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · show 0 + 0 + 0 < 32 ∧ 0 + 0 + 1 < 32 ∧ (0 : Nat) ≠ 1
    exact ⟨by omega, by omega, by omega⟩
  · omega
  · refine dSafe_mz 32 (0 + 0) _ _ _ rfl ?_
    have hk3 : k < 3 := hk
    show 0 + 0 + 2 * (0 + k) < 32
    omega

/-- With the band at base 8 on the same device, the wire conditions fail. -/
theorem demoGadget_dSafe_refuses_a_placed_band :
    ¬ dSafe 32 0 demoGadget [("base", 8)] [] := by
  intro h
  obtain ⟨-, -, hk⟩ := h
  -- the loop cell's `dSafe` carries `off = 0` (`dSafe_mz`'s `hoff`), and here `off` is `0 + 8`
  have h0 := (hk 0 (by simp [nexpr_eval])).1
  simp [nexpr_eval] at h0

/-- The density channel of `demoGadget`, from the general rule. -/
theorem demoGadget_channel (f : Nat → Bool) :
    ∃ C : BaseCom 32, demoGadget.toBaseCom [] 32 [("base", 0)] 0 = some C
      ∧ c_eval C (pureOf 32 f) = pureOf 32 (dSem [] 0 demoGadget [("base", 0)] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem 32 (by omega) demoGadget demoGadget_dFrag [] [("base", 0)] 0
      demoGadget_dSafe
  exact ⟨C, hC, hv f⟩

/-- A `forRangeDown` of `mx_rz` cells with a `CZ` fixup, a simplified form of the release loop in
`powerProductRelease`. -/
def demoMxRzGadget : Circ :=
  Circ.forRangeDown "i" (GExpr.lit 3)
    (mxRzCell (GExpr.add (GExpr.lit 8) (GExpr.var "i"))
      (Circ.CZ (GExpr.lit 0) (GExpr.add (GExpr.lit 1) (GExpr.var "i"))))

theorem demoMxRzGadget_dFrag : dFrag demoMxRzGadget = true :=
  dFrag_mxRz _ _ rfl

/-- The wire conditions hold. The control and the target of the fixup have to differ, so the `CZ` is
`CZ 0 (1+i)`: with `CZ 0 i` the condition would fail at `i = 0`
(`demoMxRzGadget_dSafe_refuses_aliased_fixup`). -/
theorem demoMxRzGadget_dSafe : dSafe 32 0 demoMxRzGadget [] [] := by
  refine ⟨by omega, fun k hk => ?_⟩
  have hk3 : k < 3 := hk
  refine dSafe_mxRz 32 0 _ _ _ _ rfl ?_ ?_
  · show 0 + (8 + k) < 32; omega
  · show 0 + 0 < 32 ∧ 0 + (1 + k) < 32 ∧ (0 : Nat) ≠ 1 + k
    exact ⟨by omega, by omega, by omega⟩

/-- With the fixup `CZ 0 i`, the distinctness clause of `pSafe` fails at `i = 0`. -/
theorem demoMxRzGadget_dSafe_refuses_aliased_fixup :
    ¬ pSafe 32 0 (Circ.CZ (GExpr.lit 0) (GExpr.var "i")) [("i", 0)] [] := by
  rintro ⟨-, -, h⟩
  exact absurd rfl h

/-- The density channel of `demoMxRzGadget`, from the general rule. -/
theorem demoMxRzGadget_channel (f : Nat → Bool) :
    ∃ C : BaseCom 32, demoMxRzGadget.toBaseCom [] 32 [] 0 = some C
      ∧ c_eval C (pureOf 32 f) = pureOf 32 (dSem [] 0 demoMxRzGadget [] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem 32 (by omega) demoMxRzGadget demoMxRzGadget_dFrag [] [] 0
      demoMxRzGadget_dSafe
  exact ⟨C, hC, hv f⟩

end FormalRV.Shor.ProgramAdapters.CircMzFragment

#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.pSafe_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_dSem_id
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_channel_id
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_mx
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_mx
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_mxRz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_mxRz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_refuses_crossed_peephole
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.isMxRz_refuses_crossed_cell
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_accepts_cif
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_refuses_cif_with_bad_body
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_cif_bounds_the_guard_wire
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_accepts_rz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_refuses_h
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_refuses_forRangeH
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_refuses_x
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dPhase_refuses_h
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoGadget_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoGadget_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoGadget_channel
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoMxRzGadget_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoMxRzGadget_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoMxRzGadget_dSafe_refuses_aliased_fixup
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.demoMxRzGadget_channel
