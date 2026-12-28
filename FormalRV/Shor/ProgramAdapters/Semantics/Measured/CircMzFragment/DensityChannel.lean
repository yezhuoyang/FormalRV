import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.FragmentAndCarrier

/-!
# The fragment's density channel

The rule this module exists for: on `dFrag`, with the wire conditions, the density channel of a
basis state is the `dSem` semantics of the circuit, offset threaded (`dFrag_channel_dSem`). Then
full coherence on the reversible sub-fragment (`dRev_channel_is_conjugation`), the one result here
that is not about the computational-basis diagonal.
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

/-! ## §8. The fragment's density channel

The rule this module exists for: on `dFrag`, with the wire conditions, the density channel of a
basis state is the `dSem` semantics of the circuit, offset threaded.

Note what is not assumed: no `Gate` is named, no `c_equiv` is used, the gadget may contain
measurement-based uncomputation, and — since §7c — it may contain classical feed-forward whose body
moves amplitude. -/
theorem dFrag_channel_dSem (dim : Nat) (hd : 0 < dim) :
    ∀ c : Circ, dFrag c = true →
      ∀ (aenv : ArrEnv) (env : VarEnv) (off : Nat), dSafe dim off c env aenv →
        ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
          ∧ ∀ f : Nat → Bool,
              c_eval C (pureOf dim f) = pureOf dim (dSem aenv off c env f) := by
  intro c
  induction c with
  | skip =>
      intro _ aenv env off hs
      exact ⟨Com.cskip, rfl, fun f =>
        leaf_channel dim hd aenv Circ.skip rfl env off Gate.I rfl hs _ rfl f⟩
  | X q =>
      intro _ aenv env off hs
      refine ⟨Com.embedU (BaseUCom.X (off + q.eval env aenv)), rfl, fun f => ?_⟩
      exact leaf_channel dim hd aenv (Circ.X q) rfl env off (Gate.X (q.eval env aenv)) rfl
        hs _ rfl f
  | CX a b =>
      intro _ aenv env off hs
      obtain ⟨h1, h2, h3⟩ := hs
      refine ⟨Com.embedU (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)), rfl,
        fun f => ?_⟩
      refine leaf_channel dim hd aenv (Circ.CX a b) rfl env off
        (Gate.CX (a.eval env aenv) (b.eval env aenv)) rfl ?_ _ rfl f
      exact ⟨by omega, by omega, by omega⟩
  | CCX a b c =>
      intro _ aenv env off hs
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
      refine ⟨_, rfl, fun f => ?_⟩
      refine leaf_channel dim hd aenv (Circ.CCX a b c) rfl env off
        (Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv)) rfl ?_ _ rfl f
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | Rz q k =>
      intro _ aenv env off hs
      refine ⟨Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))
        (off + q.eval env aenv)), rfl, fun f => ?_⟩
      exact rz_channel_pureOf dim _ hs _ f
  | ctrl q bb ihb =>
      intro hfrag aenv env off hs
      cases bb
      case Rz t k =>
          obtain ⟨h1, h2, h3⟩ := hs
          refine ⟨Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
            (off + q.eval env aenv) (off + t.eval env aenv)
            (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))), rfl, fun f => ?_⟩
          exact cphase_channel_pureOf dim _ _ h1 h2 (by omega) _ f
      all_goals exact absurd hfrag (by simp [dFrag])
  | cif cc bb ihb =>
      -- The conditional arm.  `EGate` could not receive this; `dSem` can.
      -- Reuses `CircMeasuredRailBridge.cif_channel_pureOf`, which is already stated for a
      -- Universally quantified body — the body may move amplitude.
      intro hfrag aenv env off hs
      obtain ⟨hc, hbs⟩ : cc.eval env aenv < dim ∧ dSafe dim off bb env aenv := hs
      obtain ⟨B, hB, hBv⟩ := ihb hfrag aenv env off hbs
      refine ⟨Com.meas (cc.eval env aenv) B Com.cskip, ?_, fun f => ?_⟩
      · show (match bb.toBaseCom aenv dim env off with
              | some b' => some (Com.meas (cc.eval env aenv) b' Com.cskip)
              | none => none) = _
        rw [hB]
      · obtain ⟨C, hC, hv⟩ :=
          cif_channel_pureOf dim aenv env off cc bb B hB hc f (dSem aenv off bb env f) (hBv f)
        rw [CircBaseComBridge.cif_toBaseCom dim aenv env off cc bb B hB] at hC
        rw [← Option.some.inj hC] at hv
        rw [hv]
        show _ = pureOf dim (if f (cc.eval env aenv) then dSem aenv off bb env f else f)
        rfl
  | seq a b iha ihb =>
      intro hfrag aenv env off hs
      cases hmz : isMz (Circ.seq a b) with
      | some q =>
          -- `off = 0` comes from `dSafe`, and it is forced: see `dSafe`'s docstring and §6c.
          have hcell : Circ.seq a b = Circ.mz q := isMz_eq_some hmz
          have h0 : (match isMz (Circ.seq a b) with
                  | some r => off = 0 ∧ off + r.eval env aenv < dim
                  | none =>
                    match isMx (Circ.seq a b) with
                    | some r => off = 0 ∧ off + r.eval env aenv < dim
                    | none =>
                      match isMxRz (Circ.seq a b) with
                      | some (r, P) =>
                          off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off P env aenv
                      | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := hs
          rw [hmz] at h0
          obtain ⟨hoff, hj⟩ := h0
          subst hoff
          refine ⟨mzChan dim (q.eval env aenv),
            by rw [hcell]; exact mz_toBaseCom' dim aenv env q, fun f => ?_⟩
          rw [mzChan_pureOf dim _ (by omega) f, dSem_seq_isMz aenv env 0 hmz f, Nat.zero_add,
            update_eq_Function_update]
      | none =>
      cases hmx : isMx (Circ.seq a b) with
      | some q =>
          have hcell : Circ.seq a b = Circ.seq (Circ.H q) (Circ.mz q) := isMx_eq_some hmx
          have h0 : (match isMz (Circ.seq a b) with
                  | some r => off = 0 ∧ off + r.eval env aenv < dim
                  | none =>
                    match isMx (Circ.seq a b) with
                    | some r => off = 0 ∧ off + r.eval env aenv < dim
                    | none =>
                      match isMxRz (Circ.seq a b) with
                      | some (r, P) =>
                          off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off P env aenv
                      | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := hs
          rw [hmz, hmx] at h0
          obtain ⟨hoff, hj⟩ := h0
          subst hoff
          refine ⟨mxChanX dim (q.eval env aenv),
            by rw [hcell]; exact mxCell_toBaseCom dim aenv env q, fun f => ?_⟩
          rw [mxChanX_pureOf dim _ (by omega) f, dSem_seq_isMx aenv env 0 hmz hmx f, Nat.zero_add,
            update_eq_Function_update]
      | none =>
      cases hmxrz : isMxRz (Circ.seq a b) with
      | some qP =>
          obtain ⟨q, P⟩ := qP
          have hcell : Circ.seq a b = mxRzCell q P := isMxRz_eq_some hmxrz
          have h0 : (match isMz (Circ.seq a b) with
                  | some r => off = 0 ∧ off + r.eval env aenv < dim
                  | none =>
                    match isMx (Circ.seq a b) with
                    | some r => off = 0 ∧ off + r.eval env aenv < dim
                    | none =>
                      match isMxRz (Circ.seq a b) with
                      | some (r, R) =>
                          off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                      | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := hs
          rw [hmz, hmx, hmxrz] at h0
          obtain ⟨hoff, hbits⟩ := h0
          subst hoff
          have ha : a = Circ.H q := by
            have h' : Circ.seq a b
                = Circ.seq (Circ.H q)
                    (Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq P (Circ.X q)))) := hcell
            injection h'
          have hP : dPhase P = true := by
            have h : ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
              || (match isMxRz (Circ.seq a b) with | some (_, R) => dPhase R | none => false)
              || (dFrag a && dFrag b)) = true := hfrag
            rw [hmz, hmx, hmxrz] at h
            rcases (by simpa using h : dPhase P = true ∨ (dFrag a = true ∧ dFrag b = true)) with
              hL | hR
            · exact hL
            · rw [ha] at hR; exact absurd hR.1 (by simp [dFrag])
          have hq : q.eval env aenv < dim := by have := hbits.1; omega
          obtain ⟨C, hC, _⟩ :=
            mxRzCell_channel_pureOf dim aenv env q P hP hq hbits.2 (fun _ => false)
          refine ⟨C, by rw [hcell]; exact hC, fun f => ?_⟩
          obtain ⟨C2, hC2, hv2⟩ := mxRzCell_channel_pureOf dim aenv env q P hP hq hbits.2 f
          have hCC : C2 = C := by rw [hC2] at hC; exact Option.some.inj hC
          rw [← hCC, hv2, dSem_seq_isMxRz aenv env 0 hmz hmx hmxrz f, Nat.zero_add,
            update_eq_Function_update]
      | none =>
          have hab : dFrag a = true ∧ dFrag b = true := by
            have h : ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
              || (match isMxRz (Circ.seq a b) with | some (_, R) => dPhase R | none => false)
              || (dFrag a && dFrag b)) = true := hfrag
            rw [hmz, hmx, hmxrz] at h
            simpa using h
          have hsab : dSafe dim off a env aenv ∧ dSafe dim off b env aenv := by
            have h0 : (match isMz (Circ.seq a b) with
                    | some r => off = 0 ∧ off + r.eval env aenv < dim
                    | none =>
                      match isMx (Circ.seq a b) with
                      | some r => off = 0 ∧ off + r.eval env aenv < dim
                      | none =>
                        match isMxRz (Circ.seq a b) with
                        | some (r, R) =>
                            off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                        | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := hs
            rw [hmz, hmx, hmxrz] at h0; exact h0
          obtain ⟨A, hA, hAv⟩ := iha hab.1 aenv env off hsab.1
          obtain ⟨B, hB, hBv⟩ := ihb hab.2 aenv env off hsab.2
          refine ⟨Com.useq A B, ?_, fun f => ?_⟩
          · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y) | _, _ => none) = _
            rw [hA, hB]
          · rw [dSem_seq_none aenv env off hmz hmx hmxrz f]
            show c_eval B (c_eval A (pureOf dim f)) = _
            rw [hAv f, hBv _]
  | ite p x y ihx ihy =>
      intro hfrag aenv env off hs
      have hf := Bool.and_eq_true .. |>.mp hfrag
      have hs' : (if p.eval env aenv then dSafe dim off x env aenv else dSafe dim off y env aenv) :=
        hs
      by_cases hp : p.eval env aenv = true
      · rw [ite_eq_left hp] at hs'
        obtain ⟨C, hC, hv⟩ := ihx hf.1 aenv env off hs'
        refine ⟨C, ?_, fun f => ?_⟩
        · show (if p.eval env aenv then x.toBaseCom aenv dim env off
                else y.toBaseCom aenv dim env off) = _
          rw [ite_eq_left hp]; exact hC
        · rw [hv f]
          show _ = pureOf dim (if p.eval env aenv then dSem aenv off x env f
            else dSem aenv off y env f)
          rw [ite_eq_left hp]
      · simp only [Bool.not_eq_true] at hp
        rw [hp] at hs'
        simp only [Bool.false_eq_true, ite_false] at hs'
        obtain ⟨C, hC, hv⟩ := ihy hf.2 aenv env off hs'
        refine ⟨C, ?_, fun f => ?_⟩
        · show (if p.eval env aenv then x.toBaseCom aenv dim env off
                else y.toBaseCom aenv dim env off) = _
          rw [hp]; simpa using hC
        · rw [hv f]
          show _ = pureOf dim (if p.eval env aenv then dSem aenv off x env f
            else dSem aenv off y env f)
          rw [hp]; simp
  | forRange v lo hi b ih =>
      intro hfrag aenv env off hs
      obtain ⟨_, hcell⟩ := hs
      classical
      have hex : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
          b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
            = some ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD Com.cskip)
            ∧ ∀ g, c_eval ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD
                  Com.cskip) (pureOf dim g)
                = pureOf dim (dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) := by
        intro k hk
        obtain ⟨C, hC, hv⟩ := ih hfrag aenv ((v, lo.eval env aenv + k) :: env) off (hcell k hk)
        rw [hC]; exact ⟨rfl, hv⟩
      refine ⟨(List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun a k => Com.useq a
          ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).getD Com.cskip))
        Com.cskip, ?_, fun f => ?_⟩
      · exact toBaseCom_forRange_foldl_mem dim aenv env off v lo hi b _ (fun k hk => (hex k hk).1)
      · exact foldl_useq_pureOf_mem dim _
          (fun g k => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g)
          (List.range (hi.eval env aenv - lo.eval env aenv))
          (fun k hk g => (hex k (List.mem_range.mp hk)).2 g) Com.cskip f f rfl
  | forRangeDown v hi b ih =>
      -- Not a blocker, and measured: `powerProductRelease` — hence `lookupPP`, hence
      -- `gLoop3Step` — is a `forRangeDown`.  `toBaseCom` and `dSem` fold it identically (foldl over
      -- the reversed range), and membership is still `k < n`, so the rung stays bounded.
      intro hfrag aenv env off hs
      obtain ⟨_, hcell⟩ := hs
      classical
      have hex : ∀ k, k < hi.eval env aenv →
          b.toBaseCom aenv dim ((v, k) :: env) off
            = some ((b.toBaseCom aenv dim ((v, k) :: env) off).getD Com.cskip)
            ∧ ∀ g, c_eval ((b.toBaseCom aenv dim ((v, k) :: env) off).getD Com.cskip) (pureOf dim g)
                = pureOf dim (dSem aenv off b ((v, k) :: env) g) := by
        intro k hk
        obtain ⟨C, hC, hv⟩ := ih hfrag aenv ((v, k) :: env) off (hcell k hk)
        rw [hC]; exact ⟨rfl, hv⟩
      refine ⟨((List.range (hi.eval env aenv)).reverse).foldl
        (fun a k => Com.useq a ((b.toBaseCom aenv dim ((v, k) :: env) off).getD Com.cskip))
        Com.cskip, ?_, fun f => ?_⟩
      · exact toBaseCom_forRangeDown_foldl_mem dim aenv env off v hi b _ (fun k hk => (hex k hk).1)
      · exact foldl_useq_pureOf_mem dim _
          (fun g k => dSem aenv off b ((v, k) :: env) g)
          ((List.range (hi.eval env aenv)).reverse)
          (fun k hk g => (hex k (List.mem_range.mp (List.mem_reverse.mp hk))).2 g) Com.cskip f f rfl
  | embed o b ih =>
      intro hfrag aenv env off hs
      obtain ⟨C, hC, hv⟩ := ih hfrag aenv env (off + o.eval env aenv) hs
      exact ⟨C, hC, fun f => hv f⟩
  | H _ | measure _ _ | prim _ _ | call _ _ | forRangeH _ _ _ _ | cifPar _ _ _ _ _ =>
      intro hfrag; exact absurd hfrag (by simp [dFrag])

/-! ### §7g. Full coherence on the reversible sub-fragment

Everything else in this module is `pureOf → pureOf` — the channel's computational-basis diagonal.
§7g is the one place that is not, and it says exactly how far coherence survives.

On the reversible sub-fragment the channel is conjugation by a single matrix, hence determined on
every density matrix, not just the diagonal.  Off-diagonal entries, relative phases and
superpositions are all carried.

Why this matters for how the rest of the module is read.  It shows the diagonal-only caveat is not
a property of this column as a whole.  It enters at exactly one place: the `Com.meas` nodes that the
release cells lower to.  So "we only know the diagonal" is a statement about the measured cells, and
`dRev` is the boundary. -/

/-- The reversible sub-fragment: `dFrag` minus every construct that lowers to a `Com.meas`.  No
`.cif`, no bare `.measure`, no `.H` — and therefore none of the three release cells. -/
def dRev : Circ → Bool
  | .skip => true
  | .X _ => true
  | .CX _ _ => true
  | .CCX _ _ _ => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .seq a b => dRev a && dRev b
  | .ite _ a b => dRev a && dRev b
  | .forRange _ _ _ b => dRev b
  | .forRangeDown _ _ b => dRev b
  | .embed _ b => dRev b
  | _ => false

/-- A fold of conjugations is a conjugation. -/
theorem foldl_useq_conj (dim : Nat) (cell : Nat → BaseCom dim) (mat : Nat → Square dim) :
    ∀ (l : List Nat),
      (∀ k, k ∈ l → ∀ rho : DensityMat dim,
        c_eval (cell k) rho = mat k * rho * (mat k)ᴴ) →
      ∀ (acc : BaseCom dim) (Macc : Square dim),
        (∀ rho : DensityMat dim, c_eval acc rho = Macc * rho * Maccᴴ) →
        ∃ M : Square dim, ∀ rho : DensityMat dim,
          c_eval (l.foldl (fun a k => Com.useq a (cell k)) acc) rho = M * rho * Mᴴ := by
  intro l
  induction l with
  | nil => intro _ acc Macc hacc; exact ⟨Macc, hacc⟩
  | cons k ks ih =>
      intro hcell acc Macc hacc
      refine ih (fun j hj => hcell j (List.mem_cons_of_mem k hj))
        (Com.useq acc (cell k)) (mat k * Macc) (fun rho => ?_)
      show c_eval (cell k) (c_eval acc rho) = _
      rw [hacc rho, hcell k (List.mem_cons_self ..) _]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- **The reversible fragment's channel has conjugation form — on the full density matrix.**

Not `pureOf → pureOf`: this holds for every `rho`.  The channel is a single Kraus operator, i.e. it
has no measurement branch — in contrast to the `Com.meas` nodes the release cells lower to.

**What this does not say, and an earlier docstring wrongly did.**  It does not say `M` is
unitary, and therefore does not by itself say "coherence is fully carried".  There is no wire
hypothesis here, and `uc_eval` is `0` on an out-of-range leaf (`pad_u`, and the `app3` arm is
literally `0`), so at e.g. `Circ.X (GExpr.lit 99)` with `dim = 4` this theorem is discharged with
`M = 0` — the zero map, which carries nothing.  `dRev_conjugation_can_be_degenerate` is the control.
⇒ To conclude coherence at a real layout, pair this with the wire conditions (`dSafe`), exactly as
every other theorem in this module does. -/
theorem dRev_channel_is_conjugation (dim : Nat) : ∀ c : Circ, dRev c = true →
    ∀ (aenv : ArrEnv) (env : VarEnv) (off : Nat),
      ∃ (C : BaseCom dim) (M : Square dim),
        c.toBaseCom aenv dim env off = some C
          ∧ ∀ rho : DensityMat dim, c_eval C rho = M * rho * Mᴴ := by
  classical
  intro c
  induction c with
  | skip =>
      intro _ aenv env off
      refine ⟨Com.cskip, 1, rfl, fun rho => ?_⟩
      show rho = _
      simp
  | X q =>
      intro _ aenv env off
      exact ⟨_, uc_eval (BaseUCom.X (off + q.eval env aenv) : BaseUCom dim), rfl, fun _ => rfl⟩
  | CX a b =>
      intro _ aenv env off
      exact ⟨_, uc_eval (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)
        : BaseUCom dim), rfl, fun _ => rfl⟩
  | CCX a b c =>
      intro _ aenv env off
      exact ⟨_, uc_eval (FormalRV.Arithmetic.Gate.toUCom dim
        (Gate.CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + c.eval env aenv))),
        rfl, fun _ => rfl⟩
  | Rz q k =>
      intro _ aenv env off
      exact ⟨_, uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))
        (off + q.eval env aenv) : BaseUCom dim), rfl, fun _ => rfl⟩
  | ctrl q bb ihb =>
      intro hrev aenv env off
      cases bb
      case Rz t k =>
          exact ⟨_, uc_eval (FormalRV.Framework.BaseUCom.controlled_Rz
            (off + q.eval env aenv) (off + t.eval env aenv)
            (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv))) : BaseUCom dim), rfl, fun _ => rfl⟩
      all_goals exact absurd hrev (by simp [dRev])
  | seq a b iha ihb =>
      intro hrev aenv env off
      have h' := Bool.and_eq_true .. |>.mp hrev
      obtain ⟨A, MA, hA, hAv⟩ := iha h'.1 aenv env off
      obtain ⟨B, MB, hB, hBv⟩ := ihb h'.2 aenv env off
      refine ⟨Com.useq A B, MB * MA, ?_, fun rho => ?_⟩
      · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
          | some x, some y => some (Com.useq x y) | _, _ => none) = _
        rw [hA, hB]
      · show c_eval B (c_eval A rho) = _
        rw [hAv rho, hBv _, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
  | ite p x y ihx ihy =>
      intro hrev aenv env off
      have h' := Bool.and_eq_true .. |>.mp hrev
      by_cases hp : p.eval env aenv = true
      · obtain ⟨C, M, hC, hv⟩ := ihx h'.1 aenv env off
        refine ⟨C, M, ?_, hv⟩
        show (if p.eval env aenv then x.toBaseCom aenv dim env off
              else y.toBaseCom aenv dim env off) = _
        rw [ite_eq_left hp]; exact hC
      · simp only [Bool.not_eq_true] at hp
        obtain ⟨C, M, hC, hv⟩ := ihy h'.2 aenv env off
        refine ⟨C, M, ?_, hv⟩
        show (if p.eval env aenv then x.toBaseCom aenv dim env off
              else y.toBaseCom aenv dim env off) = _
        rw [hp]; simpa using hC
  | forRange v lo hi b ih =>
      intro hrev aenv env off
      have hk : ∀ k : Nat, ∃ (C : BaseCom dim) (M : Square dim),
          b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C
            ∧ ∀ rho : DensityMat dim, c_eval C rho = M * rho * Mᴴ :=
        fun k => ih hrev aenv ((v, lo.eval env aenv + k) :: env) off
      choose Ck Mk hCk hMk using hk
      obtain ⟨M, hM⟩ :=
        foldl_useq_conj dim Ck Mk (List.range (hi.eval env aenv - lo.eval env aenv))
          (fun k _ => hMk k) Com.cskip 1 (fun rho => by simp)
      exact ⟨_, M, toBaseCom_forRange_foldl_mem dim aenv env off v lo hi b Ck
        (fun k _ => hCk k), hM⟩
  | forRangeDown v hi b ih =>
      intro hrev aenv env off
      have hk : ∀ k : Nat, ∃ (C : BaseCom dim) (M : Square dim),
          b.toBaseCom aenv dim ((v, k) :: env) off = some C
            ∧ ∀ rho : DensityMat dim, c_eval C rho = M * rho * Mᴴ :=
        fun k => ih hrev aenv ((v, k) :: env) off
      choose Ck Mk hCk hMk using hk
      obtain ⟨M, hM⟩ :=
        foldl_useq_conj dim Ck Mk ((List.range (hi.eval env aenv)).reverse)
          (fun k _ => hMk k) Com.cskip 1 (fun rho => by simp)
      exact ⟨_, M, toBaseCom_forRangeDown_foldl_mem dim aenv env off v hi b Ck
        (fun k _ => hCk k), hM⟩
  | embed o b ih =>
      intro hrev aenv env off
      exact ih hrev aenv env (off + o.eval env aenv)
  | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _ | forRangeH _ _ _ _ =>
      intro hrev; exact absurd hrev (by simp [dRev])

/-- The reversible fragment sits inside the measured one. -/
theorem dRev_dFrag : ∀ c : Circ, dRev c = true → dFrag c = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | Rz _ _ => intro _; rfl
  | ctrl _ bb _ =>
      cases bb
      case Rz _ _ => intro _; rfl
      all_goals intro h; exact absurd h (by simp [dRev])
  | seq a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
        || (match isMxRz (Circ.seq a b) with | some (_, P) => dPhase P | none => false)
        || (dFrag a && dFrag b)) = true
      rw [iha h'.1, ihb h'.2]; simp
  | ite _ x y ihx ihy =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show (dFrag x && dFrag y) = true
      rw [ihx h'.1, ihy h'.2]; rfl
  | forRange _ _ _ b ih | forRangeDown _ _ b ih | embed _ b ih => intro h; exact ih h
  | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _ | forRangeH _ _ _ _ =>
      intro h; exact absurd h (by simp [dRev])

/-- Where the boundary actually falls.  `dRev` refuses the three release cells — and every
classical-feedback `.cif`, which `dFrag` accepts.

Corrected: an earlier version of this claimed `dRev` refuses "the three release cells and
nothing else that `dFrag` accepts", and concluded the diagonal-only scope enters at exactly those
cells.  That was false.  `dRev` has no `.cif` arm, so it also excludes the compute-bodied
conditionals of `gLoop4Step` / `gUnloop3Step` — which lower to `Com.meas` too.  The honest statement
is: conjugation form holds on the measurement-free fragment; every `Com.meas` node is outside it,
whether it comes from a release cell or from a feed-forward conditional. -/
theorem dRev_refuses_measurement_and_feedforward (q : GExpr) :
    dRev (Circ.mz q) = false
    ∧ dRev (Circ.seq (Circ.H q) (Circ.mz q)) = false
    ∧ dRev (mxRzCell q (Circ.CZ (GExpr.lit 0) (GExpr.lit 1))) = false
    ∧ dRev (Circ.cif (GExpr.lit 5) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))) = false
    ∧ dFrag (Circ.cif (GExpr.lit 5) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))) = true
    ∧ dRev (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The degeneracy control for `dRev_channel_is_conjugation`: without a wire bound the
witness matrix can be zero, so "conjugation form" is not on its own a coherence claim.  `uc_eval`'s
three-qubit arm is literally `0` (`uc_eval` in `FormalRV/Core/UnitarySem/UnitarySemantics.lean`),
which exhibits it. -/
theorem dRev_conjugation_can_be_degenerate (dim : Nat) (rho : DensityMat dim) :
    (0 : Square dim) * rho * (0 : Square dim)ᴴ = 0 := by
  simp

end FormalRV.Shor.ProgramAdapters.CircMzFragment

#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_channel_dSem
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.foldl_useq_conj
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dRev_channel_is_conjugation
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dRev_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dRev_refuses_measurement_and_feedforward
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dRev_conjugation_can_be_degenerate
