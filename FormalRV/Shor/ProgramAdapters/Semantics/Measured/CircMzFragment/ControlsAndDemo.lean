import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.DensityChannel

/-!
# The phase layer inside the fragment, the controls and a real composite

The phase language inside the measured fragment (`dPhase_dFrag`, `pSafe_dSafe`); the controls,
which show the guard satisfiable and each refusal attributable (`dFrag_mz`,
`dFrag_refuses_crossed_peephole`, `dFrag_accepts_cif`, `dFrag_refuses_h`); and the rule run on a
real composite of the `gidneyModAddSub` shape (`demoGadget_channel`, `demoMxRzGadget_channel`).
-/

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

Downstream of §8, so no circularity: these say the small language of §2 embeds in the big one. -/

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

/-- …and its wire conditions are the fragment's. -/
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

/-- **A phase sub-circuit's channel, via the fragment.**  The §4c statement recovered as a
corollary of §8, confirming the two routes agree.  Diagonal only. -/
theorem dPhase_channel_id (dim : Nat) (hd : 0 < dim) (c : Circ) (hp : dPhase c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hs : pSafe dim off c env aenv) :
    ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, c_eval C (pureOf dim f) = pureOf dim f := by
  obtain ⟨C, hC, hv⟩ := dFrag_channel_dSem dim hd c (dPhase_dFrag c hp) aenv env off
    (pSafe_dSafe dim c hp aenv env off hs)
  exact ⟨C, hC, fun f => by rw [hv f, dPhase_dSem_id c hp env aenv off f]⟩

/-! ## §10. Controls — the guard is satisfiable, and each refusal is attributable -/

/-- Positive: the shipped Z-basis release cell is in the fragment, at ∀ wire expression. -/
theorem dFrag_mz (q : GExpr) : dFrag (Circ.mz q) = true := by
  show ((isMz (Circ.mz q)).isSome || (isMx (Circ.mz q)).isSome
    || (match isMxRz (Circ.mz q) with | some (_, P) => dPhase P | none => false)
    || (dFrag (Circ.measure q q) && dFrag (Circ.cif q (Circ.X q)))) = true
  rw [isMz_mz]
  rfl

/-- The Z-basis cell's wire condition, packaged — the form a caller supplies.

Claim restated: `off = 0` is now part of the obligation, because the release aliases its record
slot to its qubit and the lowering no longer shifts record slots (see `dSafe`'s docstring). -/
theorem dSafe_mz (dim off : Nat) (q : GExpr) (env : VarEnv) (aenv : ArrEnv) (hoff : off = 0)
    (h : off + q.eval env aenv < dim) : dSafe dim off (Circ.mz q) env aenv := by
  show (match isMz (Circ.mz q) with
        | some r => off = 0 ∧ off + r.eval env aenv < dim
        | none => _)
  rw [isMz_mz]
  exact ⟨hoff, h⟩

/-- Positive: the X-basis release cell is in the fragment too, at ∀ wire expression. -/
theorem dFrag_mx (q : GExpr) : dFrag (Circ.seq (Circ.H q) (Circ.mz q)) = true := by
  show ((isMz (Circ.seq (Circ.H q) (Circ.mz q))).isSome
    || (isMx (Circ.seq (Circ.H q) (Circ.mz q))).isSome
    || (match isMxRz (Circ.seq (Circ.H q) (Circ.mz q)) with
        | some (_, P) => dPhase P | none => false)
    || (dFrag (Circ.H q) && dFrag (Circ.mz q))) = true
  rw [isMx_mx]
  rfl

/-- The X-basis cell's wire condition, packaged.  Claim restated with `off = 0`; here the
restriction is not merely a relabelling — at `off ≠ 0` the cell's output is a genuine mixture (§6c
note 2). -/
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

/-- Positive: the paper's `mx_rz` cell is in the fragment, at ∀ wire expression and ∀ phase
fixup.  This is the cell `mzPeep?` — hence `toEGate` — cannot see. -/
theorem dFrag_mxRz (q : GExpr) (P : Circ) (hP : dPhase P = true) :
    dFrag (mxRzCell q P) = true := by
  show ((isMz (mxRzCell q P)).isSome || (isMx (mxRzCell q P)).isSome
    || (match isMxRz (mxRzCell q P) with | some (_, R) => dPhase R | none => false)
    || (dFrag (Circ.H q) && dFrag (Circ.seq (Circ.measure q q)
          (Circ.cif q (Circ.seq P (Circ.X q)))))) = true
  rw [isMz_none_of_mxRzCell, isMx_none_of_mxRzCell, isMxRz_mxRzCell]
  simp [hP]

/-- …and its wire condition, packaged.  Claim restated with `off = 0` (§6c note 2). -/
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

/-- Negative #1, attributable to `isMz`'s narrowness — and the sharpest control in this
module.  A peephole whose classical slot differs from the measured wire passes `mzFragment`, because
`mzPeep?` accepts it and the denote rail is right to.  `dFrag` refuses it, because on the density
rail `Circ.cif` branches on the quantum wire, so this circuit measures wire 0 and then conditions on
wire 1 — not a reset of anything. -/
theorem dFrag_refuses_crossed_peephole :
    mzFragment (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
      (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0)))) = true
    ∧ dFrag (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
      (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0)))) = false :=
  ⟨rfl, rfl⟩

/-- Negative #2, attributable to `isMxRz`'s four index checks: the same crossing, one level
up, inside an `mx_rz` cell.  Measured on wire 0, conditioned on wire 1 ⇒ refused, and it fails at
the recogniser rather than anywhere downstream. -/
theorem isMxRz_refuses_crossed_cell :
    isMxRz (mxRzCell (GExpr.lit 0) (Circ.CZ (GExpr.lit 2) (GExpr.lit 3)))
        = some ((GExpr.lit 0), Circ.CZ (GExpr.lit 2) (GExpr.lit 3))
    ∧ isMxRz (Circ.seq (Circ.H (GExpr.lit 0))
      (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 0))
        (Circ.cif (GExpr.lit 1)
          (Circ.seq (Circ.CZ (GExpr.lit 2) (GExpr.lit 3)) (Circ.X (GExpr.lit 0)))))) = none :=
  ⟨isMxRz_mxRzCell _ _, rfl⟩

/-- Positive #4 — **the conditional arm, at both body kinds.**  A `cif` whose body is a
phase network is in the fragment (that is `ventPhaseup`'s case, where both rails are the identity on
the diagonal), and so is a `cif` whose body moves amplitude (that is `gLoop4Step`'s and
`gUnloop3Step`'s case, where `dSem` genuinely branches).

The second conjunct is what changed when `dEGate` was replaced by `dSem` (§7c).  Under the old
`EGate`-valued carrier it was `false`, and it had to be: `EGate` has no conditional constructor, so
admitting a compute body would have claimed the channel runs nothing while it runs the body. -/
theorem dFrag_accepts_cif :
    dFrag (Circ.cif (GExpr.lit 5) (Circ.CZ (GExpr.lit 0) (GExpr.lit 1))) = true
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.X (GExpr.lit 0))) = true
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Negative #3, attributable to the body — the conditional arm is not a blanket amnesty.
A `cif` whose body leaves the fragment is still refused, so `dFrag` cannot launder an `H`, a bare
`measure`, or an un-inlined `call` by wrapping it in a conditional. -/
theorem dFrag_refuses_cif_with_bad_body :
    dFrag (Circ.cif (GExpr.lit 5) (Circ.H (GExpr.lit 0))) = false
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.call "anything" [] MapExpr.idM)) = false
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.measure (GExpr.lit 0) (GExpr.lit 0))) = false :=
  ⟨rfl, rfl, rfl⟩

/-- …and the conditional's guard wire carries a real obligation: `dSafe` bounds it, so a
`cif` reading a wire off the end of the device is refused. -/
theorem dSafe_cif_bounds_the_guard_wire :
    ¬ dSafe 4 0 (Circ.cif (GExpr.lit 5) (Circ.X (GExpr.lit 0))) [] [] := by
  rintro ⟨h, -⟩
  have h5 : (5 : Nat) < 4 := h
  omega

/-- `Circ.Rz` is in the fragment.  Correction to an earlier reading of this column: no
`rzFree` guard is required.  The two rails really do disagree on `Rz` as terms, but the disagreement
is a unit-modulus phase, and the `pureOf` column cannot see it (§4b). -/
theorem dFrag_accepts_rz : dFrag (Circ.Rz (GExpr.lit 0) (GExpr.lit 1)) = true := rfl

/-- Negative #4 — a bare `.H` is refused, so the fragment cannot silently absorb a Hadamard
outside a recognised X-basis cell. -/
theorem dFrag_refuses_h : dFrag (Circ.H (GExpr.lit 0)) = false := rfl

/-- Negative #5 — `forRangeH` is still refused, and that is a measured choice, not an oversight:
no gadget in the frozen `envD` reachable from `gLoop3Step` / `gLoop4Step` / `gUnloop3Step` contains
one.  `forRangeDown` is admitted because `powerProductRelease` uses it.  Admitting `forRangeH` needs
`foldr` twins of `toBaseCom_foldl_mem` and `foldl_useq_pureOf_mem`, which nothing currently pays
for. -/
theorem dFrag_refuses_forRangeH :
    dFrag (Circ.forRangeH "k" (GExpr.lit 0) (GExpr.lit 3) (Circ.X (GExpr.lit 0))) = false := rfl

/-- Not vacuous — a real two-gate phase network is in `dPhase`, and `.ite` (the arm the vent's
`maskedPhaseFlips` needs) is exercised. -/
theorem dPhase_inhabited :
    dPhase (Circ.seq (Circ.Rz (GExpr.lit 0) (GExpr.lit 2))
      (Circ.ctrl (GExpr.lit 0) (Circ.Rz (GExpr.lit 1) (GExpr.lit 3)))) = true
    ∧ dPhase (Circ.forRange "mL" (GExpr.lit 0) (GExpr.lit 4)
        (Circ.ite (GPred.testBit (GExpr.lit 3) (GExpr.lit 1))
          (Circ.CZ (GExpr.lit 0) (GExpr.lit 1)) Circ.skip)) = true :=
  ⟨rfl, rfl⟩

/-- …and it refuses anything that moves amplitude between basis states, which is what makes
`pSafe_channel_id` a real constraint rather than a restatement. -/
theorem dPhase_refuses_x : dPhase (Circ.X (GExpr.lit 0)) = false := rfl

theorem dPhase_refuses_h : dPhase (Circ.H (GExpr.lit 0)) = false := rfl

/-! ## §11. The rule fires on a real composite

`gidneyModAddSub` (`gLoop3Step` limb 4) has the shape *reversible cascade ; loop of release cells ;
reversible tail*, at an `embed` offset.  §11 runs the rule on exactly that shape, so the theorem is
exercised rather than merely stated.  `demoMxRzGadget` does the same for the `mx_rz` column: a
`forRangeDown` of `mx_rz` cells, which is `powerProductRelease`'s shape. -/

/-- A release loop over a stride-2 band, sitting inside an `embed`, after a CX — limb 4's shape. -/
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

/-- **The band is at 0, and it cannot be anywhere else — that is the finding.**

    This used to read `[("base", 8)]`, and it was true while `Circ.toBaseCom` discarded the record
    index: `Circ.mz q = measure q q ⨾ cif q (X q)` measured and re-measured the same shifted wire,
    so the cell survived any placement.  The lowering now honours the record index and does not
    shift it by `off` (matching `Circ.runAt`), so inside `embed 8` the cell measures qubit `8 + q`
    and writes record slot `q` — two different wires — and the release no longer closes.
    `dSafe_mz`'s `hoff : off = 0` is exactly that restriction, and it is why the band moved.

    The placed release is `Circ.mzInto q rec`, whose channel holds at ∀ offset
    (`CircMeasuredRailBridge.mzInto_channel_pureOf`): naming the record separately is what lets it
    be placed.  `demoGadget_dSafe_refuses_a_placed_band` below pins the refusal, attributably. -/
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

/-- **The attributable refusal.**  Same gadget, same device, band moved off zero — and the
    obligation is now unsatisfiable, for the one reason above.  Without this the `base = 0` in
    `demoGadget_dSafe` reads as an arbitrary choice rather than the only admissible one. -/
theorem demoGadget_dSafe_refuses_a_placed_band :
    ¬ dSafe 32 0 demoGadget [("base", 8)] [] := by
  intro h
  obtain ⟨-, -, hk⟩ := h
  -- the loop cell's `dSafe` carries `off = 0` (`dSafe_mz`'s `hoff`), and here `off` is `0 + 8`
  have h0 := (hk 0 (by simp [nexpr_eval])).1
  simp [nexpr_eval] at h0

/-- **The engine, exercised.**  A measured composite gadget's density channel, obtained from
the general rule with no gadget-specific argument. -/
theorem demoGadget_channel (f : Nat → Bool) :
    ∃ C : BaseCom 32, demoGadget.toBaseCom [] 32 [("base", 0)] 0 = some C
      ∧ c_eval C (pureOf 32 f) = pureOf 32 (dSem [] 0 demoGadget [("base", 0)] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem 32 (by omega) demoGadget demoGadget_dFrag [] [("base", 0)] 0
      demoGadget_dSafe
  exact ⟨C, hC, hv f⟩

/-- `powerProductRelease`'s shape: a `forRangeDown` of `mx_rz` cells with a `CZ` fixup — the
two constructs this session added, in the arrangement the frozen gadget actually uses. -/
def demoMxRzGadget : Circ :=
  Circ.forRangeDown "i" (GExpr.lit 3)
    (mxRzCell (GExpr.add (GExpr.lit 8) (GExpr.var "i"))
      (Circ.CZ (GExpr.lit 0) (GExpr.add (GExpr.lit 1) (GExpr.var "i"))))

theorem demoMxRzGadget_dFrag : dFrag demoMxRzGadget = true :=
  dFrag_mxRz _ _ rfl

/-- The wire conditions at a real layout.  Attributable: the fixup's control and target must
differ, so the `CZ` is `CZ 0 (1+i)` and not `CZ 0 i` — the loop index reaches `0`, and at `CZ 0 i`
this obligation is false at `i = 0`.  That is the branch a bad layout is caught in;
`demoMxRzGadget_dSafe_refuses_aliased_fixup` pins it. -/
theorem demoMxRzGadget_dSafe : dSafe 32 0 demoMxRzGadget [] [] := by
  refine ⟨by omega, fun k hk => ?_⟩
  have hk3 : k < 3 := hk
  refine dSafe_mxRz 32 0 _ _ _ _ rfl ?_ ?_
  · show 0 + (8 + k) < 32; omega
  · show 0 + 0 < 32 ∧ 0 + (1 + k) < 32 ∧ (0 : Nat) ≠ 1 + k
    exact ⟨by omega, by omega, by omega⟩

/-- The negative control for the above, failing for the right reason: with the fixup aliased
to the loop index (`CZ 0 i`), `pSafe`'s distinctness clause is unsatisfiable at `i = 0`.  So
`dSafe`'s phase-fixup obligation is a real constraint on the layout, not a formality. -/
theorem demoMxRzGadget_dSafe_refuses_aliased_fixup :
    ¬ pSafe 32 0 (Circ.CZ (GExpr.lit 0) (GExpr.var "i")) [("i", 0)] [] := by
  rintro ⟨-, -, h⟩
  exact absurd rfl h

/-- **The `mx_rz` column, exercised.** -/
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
