import FormalRV.Descent.Passes.CczLeaf.AndText
import FormalRV.Descent.Passes.CczLeaf.CcxAlloc
import FormalRV.QParamPPM.CczTeleport.And.AndBody

/-!
# The S-AND template at one parameter point: its instruction list and its allocation

`andTelAt` instantiates to the instruction list `andList` (`inst_and`); the scoper renames its
twelve sites to the next twelve fresh ones (`scopeL_and`).  `andList` allocates to the command
`CczTeleport.andCom` at the placed wires (`and_allocated`): the data and the six sites of the
head `andWireN`, the six reset records, the twelve measurement records, the two fix-ups the
allocated `CNOT` blocks `cnotCom` and the frames the allocated `Z`/`X` frames.  36 emitter
records: 6 resets, 12 measurements, 9 per fix-up.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamPPM.PauliBasisPin (groundAxis measurementCom meas_pauli_allocated)
open FormalRV.QParamSpecPPM.FrameDictionary (frameCom)
open FormalRV.QParamSpecPPM.GenericRotationAllocation (frame_allocated prep_y_allocated afterPrep)
open FormalRV.QParamPPM.QuarterRotEncapsulation (mzIntoComC prepYComC)
open FormalRV.QParamPPM.CczTeleport
open FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax (next next_eval axis_data axis_joint axis_anc)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-! ## The instruction list -/

/-- A body under the records `m i`, `i` in `g`, the first outermost. -/
def andOn (m : Nat → GExpr) (g : List Nat) (body : QParamPPMAST) : QParamPPMAST :=
  g.foldr (fun i b ↦ .cond ⟨m i, .m⟩ b) body

/-- The guards of the `X` frames on the target, by record number. -/
def andXI : List (List Nat) := [[], [0], [1], [3], [4], [10], [5, 6]]

/-- The guards of `k = 1 + [0] + [1] + [2] + [9] + [11]` under `u`, by record number. -/
def andKI (u : List Nat) : List (List Nat) := [u, u ++ [0], u ++ [1], u ++ [2], u ++ [9], u ++ [11]]

/-- The twelve recorded measurements of the template. -/
def andMeasList (s m : Nat → GExpr) (a b t : GExpr) : List (List PFactorS × GExpr) :=
  [ ([⟨s 3, .z, .anc⟩, ⟨s 4, .z, .anc⟩, ⟨s 5, .z, .anc⟩], m 0), ([⟨s 5, .x, .anc⟩], m 1)
  , ([⟨s 2, .z, .anc⟩, ⟨s 3, .z, .anc⟩], m 2), ([⟨s 2, .x, .anc⟩], m 3), ([⟨s 3, .x, .anc⟩], m 4)
  , ([⟨a, .z, .q⟩, ⟨s 0, .z, .anc⟩], m 5), ([⟨b, .z, .q⟩, ⟨s 1, .z, .anc⟩], m 6)
  , ([⟨s 0, .x, .anc⟩], m 7), ([⟨s 1, .x, .anc⟩], m 8)
  , ([⟨t, .x, .q⟩], m 9), ([⟨t, .z, .q⟩, ⟨s 4, .z, .anc⟩], m 10), ([⟨s 4, .x, .anc⟩], m 11) ]

/-- The S-AND template as an instruction list: sites `s 0 … s 11`, keys `m 0 … m 23`.  The
preparations, the twelve measurements, the two guarded `CNOT` blocks, the 27 guarded frames. -/
def andList (s m : Nat → GExpr) (a b t : GExpr) : List QParamPPMAST :=
  [.prepMagic .cczState (s 0), .prepMagic .yState (s 3), .prepMagic .yState (s 4),
      .prepMagic .yState (s 5)] ++
    ((andMeasList s m a b t).map (fun x ↦ .measP x.1 ⟨x.2, .m⟩) ++
      ([ .cond ⟨m 5, .m⟩ (QParamPPMAST.seqAll
            (cnotList (fun i ↦ s (6 + i)) (fun i ↦ m (12 + i)) b t))
       , .cond ⟨m 6, .m⟩ (QParamPPMAST.seqAll
            (cnotList (fun i ↦ s (9 + i)) (fun i ↦ m (18 + i)) a t)) ] ++
        (andXI.map (fun g ↦ andOn m g (.frameP [⟨t, .x, .q⟩])) ++
          ((andKI []).map (fun g ↦ andOn m g (.frameP [⟨t, .z, .q⟩])) ++
            (([7] :: andKI [6]).map (fun g ↦ andOn m g (.frameP [⟨a, .z, .q⟩])) ++
              ([8] :: andKI [5]).map (fun g ↦ andOn m g (.frameP [⟨b, .z, .q⟩])))))))

/-- **The S-AND template at a parameter point** is the instruction list at the evaluated site,
record base and operands. -/
theorem inst_and (genv : PPMGadgetEnv) (ae : ArrEnv) (env : VarEnv) (f : Nat)
    (s mb a b t : GExpr) :
    inst genv ae (f + 64) env (andTelAt s mb a b t) =
      some (andList (litFrom (s.eval env ae)) (litFrom (mb.eval env ae))
        (litE env ae a) (litE env ae b) (litE env ae t)) := by
  simp [andTelAt, cnotQuartersAt, quarterAt, mAt, QParamPPMAST.seqAll, inst, litE, litF, litC,
    andList, andMeasList, andXI, andKI, andOn, cnotList, litFrom,
    NamedQuarterAllocation.instructions, FormalRV.Symbolic.NExpr.eval, Nat.add_assoc]

/-- **The scoper on the ground S-AND template**: its twelve sites become the next twelve fresh
ones; nothing else changes. -/
theorem scopeL_and (genv : PPMGadgetEnv) (F bb A : Nat) (am : AMap) (m : Nat → GExpr)
    (a b t : GExpr) :
    scopeL genv (F + 64) (.lit bb) am (andList (litFrom A) m a b t) =
      some (andList (litFrom bb) m a b t, .lit (bb + 12), []) := by
  have hy : (MagicSpecies.yState == MagicSpecies.cczState) = false := rfl
  simp [andList, andMeasList, andXI, andKI, andOn, cnotList,
    NamedQuarterAllocation.instructions, scopeL, inlineAt, readsAnc, QParamPPMAST.seqAll, axis,
    factor, litFrom, addIndex_lit, hy, Nat.add_assoc]

/-! ## Allocation of guarded frames and of runs of measurements -/

section generic

variable {cfg : Placement} {ae : ArrEnv} {dim : Nat} {env : VarEnv}

/-- A body under guards allocates to its command under the guards' wires. -/
theorem guard_allocated {st : ACursor} (m wire : Nat → GExpr) : ∀ (g : List Nat),
    (∀ i ∈ g, (st.cmap.find? (fun e ↦ e.1 == m i)).map Prod.snd = some (wire i)) →
    ∀ {p : QParamPPMAST} {C : BaseCom dim}, AllocatedAs cfg st st ae dim env p C →
      AllocatedAs cfg st st ae dim env (andOn m g p)
        (guardCom (g.map (fun i ↦ (wire i).eval env ae)) C)
  | [], _, _, _, h => h
  | i :: g, hl, _, _, h =>
      AllocatedAs.condM (m i) (wire i) (hl i List.mem_cons_self)
        (guard_allocated m wire g (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)) h)

/-- The guarded copies of one frame allocate to `framesCom`. -/
theorem frames_allocated {st : ACursor} (m wire : Nat → GExpr) (P : List PFactorS)
    (D : Square dim) : ∀ (gs : List (List Nat)),
    (∀ g ∈ gs, ∀ i ∈ g, (st.cmap.find? (fun e ↦ e.1 == m i)).map Prod.snd = some (wire i)) →
      AllocatedAs cfg st st ae dim env
        (QParamPPMAST.seqAll (gs.map (fun g ↦ andOn m g (.frameP P))))
        (framesCom (gs.map (fun g ↦ ((g.map (fun i ↦ (wire i).eval env ae),
          frameCom ae dim env cfg.ancBase cfg.dataOff P, D) : FrameItem dim))))
  | [], _ => QParamSpecPPM.ContextualAllocation.AllocatedAs.nop cfg st ae dim env
  | g :: gs, hl =>
      QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append [andOn m g (.frameP P)] _
        (guard_allocated m wire g (hl g List.mem_cons_self) (frame_allocated cfg st ae dim env P))
        (frames_allocated m wire P D gs (fun g' hg' ↦ hl g' (List.mem_cons_of_mem _ hg')))

theorem framesCom_append_eval : ∀ (L₁ L₂ : List (FrameItem dim)) (ρ : DensityMat dim),
    c_eval (framesCom (L₁ ++ L₂)) ρ = c_eval (Com.useq (framesCom L₁) (framesCom L₂)) ρ
  | [], L₂, ρ => by simp [framesCom]
  | x :: L₁, L₂, ρ => by
      simp only [List.cons_append, framesCom, c_eval_useq]
      rw [framesCom_append_eval L₁ L₂]
      simp only [c_eval_useq]

variable (cfg ae dim env)

/-- The cursor after recorded measurements into the keys of a list. -/
def measCur : ACursor → List GExpr → ACursor
  | s, [] => s
  | s, k :: ks => measCur (afterMeas cfg s k) ks

/-- The command a run of recorded measurements allocates to. -/
noncomputable def measRunCom : ACursor → List (List PFactorS × GExpr) → BaseCom dim
  | _, [] => Com.cskip
  | s, x :: xs =>
      Com.useq (measurementCom dim (cfg.measAnc.eval env ae)
          ((GExpr.add cfg.mBase s.base).eval env ae) (groundAxis cfg.ancBase cfg.dataOff ae env x.1))
        (measRunCom (afterMeas cfg s x.2) xs)

theorem meas_run_allocated : ∀ (s : ACursor) (xs : List (List PFactorS × GExpr)),
    AllocatedAs cfg s (measCur cfg s (xs.map Prod.snd)) ae dim env
      (QParamPPMAST.seqAll (xs.map (fun x ↦ .measP x.1 ⟨x.2, .m⟩)))
      (measRunCom cfg ae dim env s xs)
  | s, [] => QParamSpecPPM.ContextualAllocation.AllocatedAs.nop cfg s ae dim env
  | s, x :: xs =>
      QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append [.measP x.1 ⟨x.2, .m⟩] _
        (meas_pauli_allocated cfg s ae dim env x.1 x.2)
        (meas_run_allocated (afterMeas cfg s x.2) xs)

end generic

/-! ## The template's cursors and its allocation -/

section

variable (cfg : Placement) (st : ACursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
variable (m : Nat → GExpr)

/-- The cursor after the four preparations and the first `k` measurements. -/
def andCk : Nat → ACursor
  | 0 => afterPrep (afterPrep (afterPrep (afterCcz st)))
  | k + 1 => afterMeas cfg (andCk k) (m k)

/-- The cursor after the first fix-up block. -/
def andB1 : ACursor := czAfter cfg (andCk cfg st m 12) (fun i ↦ m (12 + i))

/-- The cursor after the whole template. -/
def andAfter : ACursor := czAfter cfg (andB1 cfg st m) (fun i ↦ m (18 + i))

/-- The wire of the record the `k`-th measurement writes. -/
def andRec (k : Nat) : GExpr := .add cfg.mBase (andCk cfg st m k).base

variable (site : Nat → GExpr) (a b t : GExpr)

local notation "aB" => cfg.ancBase.eval env ae
local notation "mB" => cfg.mBase.eval env ae
local notation "MA" => cfg.measAnc.eval env ae

set_option maxHeartbeats 1600000 in
/-- **The S-AND template's instruction list allocates**, for distinct keys, to a command with
the channel of `andCom` at the placed wires: the reset records `mB + n … mB + n + 5`, the
measurement records `mB + n + 6 … mB + n + 17`, the two fix-ups the allocated `CNOT` blocks and
the frames the allocated frames. -/
theorem and_raw_allocated (hm : Function.Injective m) :
    ∃ C : BaseCom dim, AllocatedAs cfg st (andAfter cfg st m) ae dim env
        (QParamPPMAST.seqAll (andList site m a b t)) C ∧
      ∀ (n S : Nat), st.base.eval env ae = n → (∀ i, (site i).eval env ae = S + i) →
        ∀ W : Fin 9 → Fin dim, cfg.dataOff.eval env ae + a.eval env ae = W 0 →
          cfg.dataOff.eval env ae + b.eval env ae = W 1 →
          cfg.dataOff.eval env ae + t.eval env ae = W 2 →
          aB + S = W 3 → aB + (S + 1) = W 4 → aB + (S + 2) = W 5 → aB + (S + 3) = W 6 →
          aB + (S + 4) = W 7 → aB + (S + 5) = W 8 →
          ∀ ρ, c_eval (andCom W (fun i ↦ mB + (n + i)) MA (fun j ↦ mB + (n + (6 + j)))
            (zFrame cfg ae dim env a) (zFrame cfg ae dim env b) (zFrame cfg ae dim env t)
            (xFrame cfg ae dim env t)
            (cnotCom cfg ae dim env (andCk cfg st m 12) (fun i ↦ site (6 + i))
              (fun i ↦ m (12 + i)) b t)
            (cnotCom cfg ae dim env (andB1 cfg st m) (fun i ↦ site (9 + i))
              (fun i ↦ m (18 + i)) a t)) ρ = c_eval C ρ := by
  have hne : ∀ i j : Nat, i ≠ j → (m i == m j) = false := fun i j h ↦ by
    simp [hm.eq_iff, h]
  have hp := prep_ccz_allocated cfg st ae dim env (site 0)
  have y3 := prep_y_allocated cfg (afterCcz st) ae dim env (site 3)
  have y4 := prep_y_allocated cfg (afterPrep (afterCcz st)) ae dim env (site 4)
  have y5 := prep_y_allocated cfg (afterPrep (afterPrep (afterCcz st))) ae dim env (site 5)
  have hprep : AllocatedAs cfg st (andCk cfg st m 0) ae dim env
      (QParamPPMAST.seqAll [.prepMagic .cczState (site 0), .prepMagic .yState (site 3),
        .prepMagic .yState (site 4), .prepMagic .yState (site 5)]) _ :=
    hp.app (y3.app (y4.app y5))
  have hmeas : AllocatedAs cfg (andCk cfg st m 0) (andCk cfg st m 12) ae dim env _ _ :=
    meas_run_allocated cfg ae dim env (andCk cfg st m 0) (andMeasList site m a b t)
  have l12 : ∀ k, k < 12 → ((andCk cfg st m 12).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (andRec cfg st m k) := by
    intro k hk
    interval_cases k <;> simp [andCk, afterMeas, andRec, hne]
  have lB : ∀ k, k < 12 → ((andB1 cfg st m).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (andRec cfg st m k) := by
    intro k hk
    interval_cases k <;>
      simp [andB1, czAfter, NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint,
        GenericRotationAllocation.afterPrep, andCk, afterMeas, andRec, hne]
  have lA : ∀ k, k < 12 → ((andAfter cfg st m).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (andRec cfg st m k) := by
    intro k hk
    interval_cases k <;>
      simp [andAfter, andB1, czAfter, NamedQuarterAllocation.after,
        NamedQuarterAllocation.afterJoint, GenericRotationAllocation.afterPrep, andCk, afterMeas,
        andRec, hne]
  have b1 := AllocatedAs.condM (m 5) _ (l12 5 (by omega))
    (cnot_allocated cfg ae dim env (andCk cfg st m 12) (fun i ↦ site (6 + i))
      (fun i ↦ m (12 + i)) b t (fun h ↦ by simpa using! hm h) (fun h ↦ by simpa using! hm h)
      (fun h ↦ by simpa using! hm h))
  have b2 := AllocatedAs.condM (m 6) _ (lB 6 (by omega))
    (cnot_allocated cfg ae dim env (andB1 cfg st m) (fun i ↦ site (9 + i))
      (fun i ↦ m (18 + i)) a t (fun h ↦ by simpa using! hm h) (fun h ↦ by simpa using! hm h)
      (fun h ↦ by simpa using! hm h))
  have hblocks : AllocatedAs cfg (andCk cfg st m 12) (andAfter cfg st m) ae dim env
      (QParamPPMAST.seqAll [ .cond ⟨m 5, .m⟩ (QParamPPMAST.seqAll
            (cnotList (fun i ↦ site (6 + i)) (fun i ↦ m (12 + i)) b t))
        , .cond ⟨m 6, .m⟩ (QParamPPMAST.seqAll
            (cnotList (fun i ↦ site (9 + i)) (fun i ↦ m (18 + i)) a t)) ]) _ := b1.app b2
  have lG : ∀ gs : List (List Nat), (∀ g ∈ gs, ∀ i ∈ g, i < 12) →
      ∀ g ∈ gs, ∀ i ∈ g, ((andAfter cfg st m).cmap.find? (fun e ↦ e.1 == m i)).map Prod.snd =
        some (andRec cfg st m i) := fun gs h g hg i hi ↦ lA i (h g hg i hi)
  have fX := frames_allocated (cfg := cfg) (ae := ae) (env := env) (st := andAfter cfg st m) m
    (andRec cfg st m) [⟨t, .x, .q⟩] (1 : Square dim) andXI (lG _ (by decide))
  have fT := frames_allocated (cfg := cfg) (ae := ae) (env := env) (st := andAfter cfg st m) m
    (andRec cfg st m) [⟨t, .z, .q⟩] (1 : Square dim) (andKI []) (lG _ (by decide))
  have fA := frames_allocated (cfg := cfg) (ae := ae) (env := env) (st := andAfter cfg st m) m
    (andRec cfg st m) [⟨a, .z, .q⟩] (1 : Square dim) ([7] :: andKI [6]) (lG _ (by decide))
  have fB := frames_allocated (cfg := cfg) (ae := ae) (env := env) (st := andAfter cfg st m) m
    (andRec cfg st m) [⟨b, .z, .q⟩] (1 : Square dim) ([8] :: andKI [5]) (lG _ (by decide))
  have hall := QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ hprep
    (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ hmeas
      (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ hblocks
        (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ fX
          (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ fT
            (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ fA fB)))))
  refine ⟨_, hall, fun n S hn hs W h0 h1 h2 h3 h4 h5 h6 h7 h8 ρ ↦ ?_⟩
  have eR : ∀ k, k < 12 → (andRec cfg st m k).eval env ae = mB + (n + (6 + k)) := by
    intro k hk
    interval_cases k <;>
      simp [andRec, andCk, afterMeas, afterCcz, GenericRotationAllocation.afterPrep,
        FormalRV.Symbolic.NExpr.eval, hn, Nat.add_assoc]
  simp only [andCom, andTailCom, resetCom, prepCom, cczPrepCom, measAll, andMeasL, measRunCom,
    andMeasList, andFramesL, framesCom_append_eval, c_eval_useq, c_eval_skip]
  simp [framesCom, guardCom, andXI, andKI, andXG, andKG, eR, andCk, afterMeas, afterCcz,
    GenericRotationAllocation.afterPrep, groundAxis, wireOf, FormalRV.Symbolic.NExpr.eval,
    zFrame, xFrame, hn, hs, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8,
    Nat.add_assoc]

/-- **The S-AND template's instruction list allocates to `andCom` at the placed wires.** -/
theorem and_allocated (hm : Function.Injective m) (n S : Nat) (hn : st.base.eval env ae = n)
    (hs : ∀ i, (site i).eval env ae = S + i) (W : Fin 9 → Fin dim)
    (h0 : cfg.dataOff.eval env ae + a.eval env ae = W 0)
    (h1 : cfg.dataOff.eval env ae + b.eval env ae = W 1)
    (h2 : cfg.dataOff.eval env ae + t.eval env ae = W 2)
    (h3 : aB + S = W 3) (h4 : aB + (S + 1) = W 4) (h5 : aB + (S + 2) = W 5)
    (h6 : aB + (S + 3) = W 6) (h7 : aB + (S + 4) = W 7) (h8 : aB + (S + 5) = W 8) :
    AllocatedAs cfg st (andAfter cfg st m) ae dim env
      (QParamPPMAST.seqAll (andList site m a b t))
      (andCom W (fun i ↦ mB + (n + i)) MA (fun j ↦ mB + (n + (6 + j)))
        (zFrame cfg ae dim env a) (zFrame cfg ae dim env b) (zFrame cfg ae dim env t)
        (xFrame cfg ae dim env t)
        (cnotCom cfg ae dim env (andCk cfg st m 12) (fun i ↦ site (6 + i))
          (fun i ↦ m (12 + i)) b t)
        (cnotCom cfg ae dim env (andB1 cfg st m) (fun i ↦ site (9 + i))
          (fun i ↦ m (18 + i)) a t)) := by
  obtain ⟨C, hC, heq⟩ := and_raw_allocated cfg st ae dim env m site a b t hm
  exact hC.congr (heq n S hn hs W h0 h1 h2 h3 h4 h5 h6 h7 h8)

end

#verify_clean inst_and
#verify_clean scopeL_and
#verify_clean and_raw_allocated
#verify_clean and_allocated

end FormalRV.Descent.Passes
