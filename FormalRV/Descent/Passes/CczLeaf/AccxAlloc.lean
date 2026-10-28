import FormalRV.Descent.Passes.CczLeaf.AccxText
import FormalRV.Descent.Passes.CczLeaf.CcxAlloc
import FormalRV.QParamPPM.CczTeleport.Auto.AutoSteps

/-!
# The S-ACCX template at one parameter point: its allocation

`accxList` allocates to `accxAllocCom` (`accx_allocated`): nine resets and the `|AutoCCZ>`
preparation gates (`prep_autoccz_allocated`); six recorded Pauli measurements; per routing pair a
`when c:` block (two `Z` readings, four frames) and a `when !c:` block (`X c; cif c …; X c`, two
`X` readings, two frames — `AllocatedAs.condNotM`); three doubly guarded frames and the three
readout frames.  27 emitter records: 9 resets, 6 measurements, 4 per routing pair — in a pair the
slots are written `z1, z2, x1, x2` (keys `m r, m (r+2), m (r+1), m (r+3)`), both branches
allocated whichever runs.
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
open FormalRV.QParamSpecPPM.GenericRotationAllocation (frame_allocated)
open FormalRV.QParamPPM.QuarterRotEncapsulation (mzIntoComC)
open FormalRV.QParamPPM.CczTeleport (condNotCom)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- **A negated record-controlled block** (`when !m:`): the body's command between two `X`s on
the record's wire — the image of the patch's `allocCircAt` `condNot` arm,
`X w; cif w body; X w`, as `CczTeleport.condNotCom`. -/
theorem AllocatedAs.condNotM {cfg : Placement} {st st' : ACursor} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim} (name wire : GExpr)
    (hlookup : (st.cmap.find? (fun e ↦ e.1 == name)).map Prod.snd = some wire)
    (h : AllocatedAs cfg st st' ae dim env p C) :
    AllocatedAs cfg st st' ae dim env (.condNot ⟨name, .m⟩ p)
      (condNotCom (wire.eval env ae) C) := by
  obtain ⟨c, actual, ha, hd, he⟩ := h
  refine ⟨.seq (.X wire) (.seq (Circ.cif wire c) (.X wire)),
    condNotCom (wire.eval env ae) actual, ?_, ?_, fun ρ ↦ ?_⟩
  · simp only [allocCircAt, hlookup, ha, Option.map_some]
  · -- `Circ.toBaseCom` of `.X w` at offset 0 is `embedU (X (0 + w))`.
    simp only [Circ.toBaseCom, hd, Nat.zero_add, condNotCom]
  · simp only [condNotCom, FormalRV.QParamPPM.QuarterRotEncapsulation.c_eval_useq_rw,
      c_eval_meas, he]

section

variable (cfg : Placement) (st : ACursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)

/-- The cursor after a `|AutoCCZ>`: nine emitter records. -/
def afterAuto (st : ACursor) : ACursor := ⟨.add st.base (.lit 9), st.cmap⟩

/-- The command `prepare |AutoCCZ> -> anc[site]` allocates to: nine resets in site order, then
`H, H, CCX, H` on the state and, per routing pair `(p, q)` linked from `(u, v)`,
`H p; CNOT p q; H q; CNOT u p; CNOT v q` (the patch's `prepAutoCirc`/`autoPairCirc`). -/
noncomputable def autoPrepComA (site : GExpr) : BaseCom dim :=
  let A0 := cfg.ancBase.eval env ae + site.eval env ae
  let A := fun i : Nat ↦ cfg.ancBase.eval env ae + (site.eval env ae + i)
  let R0 := cfg.mBase.eval env ae + st.base.eval env ae
  let R := fun i : Nat ↦ cfg.mBase.eval env ae + (st.base.eval env ae + i)
  let H := fun w : Nat ↦ (Com.embedU (BaseUCom.H w) : BaseCom dim)
  let CX := fun u v : Nat ↦ (Com.embedU (BaseUCom.CNOT u v) : BaseCom dim)
  let pr := fun p q u v : Nat ↦
    Com.useq (H p) (Com.useq (CX p q) (Com.useq (H q) (Com.useq (CX u p) (CX v q))))
  Com.useq (mzIntoComC dim A0 R0)
  (Com.useq (mzIntoComC dim (A 1) (R 1))
  (Com.useq (mzIntoComC dim (A 2) (R 2))
  (Com.useq (mzIntoComC dim (A 3) (R 3))
  (Com.useq (mzIntoComC dim (A 4) (R 4))
  (Com.useq (mzIntoComC dim (A 5) (R 5))
  (Com.useq (mzIntoComC dim (A 6) (R 6))
  (Com.useq (mzIntoComC dim (A 7) (R 7))
  (Com.useq (mzIntoComC dim (A 8) (R 8))
    (Com.useq
      (Com.useq (H A0) (Com.useq (H (A 1))
        (Com.useq (Com.embedU (BaseUCom.CCX A0 (A 1) (A 2))) (H (A 2)))))
      (Com.useq (pr (A 3) (A 4) (A 1) (A 2))
        (Com.useq (pr (A 5) (A 6) A0 (A 2)) (pr (A 7) (A 8) A0 (A 1)))))))))))))

theorem prep_autoccz_allocated (site : GExpr) :
    AllocatedAs cfg st (afterAuto st) ae dim env (.prepAutoCcz site)
      (autoPrepComA cfg st ae dim env site) := by
  refine ⟨_, _, rfl, ?_, fun _ ↦ rfl⟩
  simp [Circ.mzInto, Circ.toBaseCom, prepAutoCirc, autoPairCirc, FormalRV.Symbolic.NExpr.eval,
    mzIntoComC, autoPrepComA]

variable (m : Nat → GExpr)

/-- The cursor after the `|AutoCCZ>` and the first `k` (head) measurements. -/
def accxC : Nat → ACursor
  | 0 => afterAuto st
  | k + 1 => afterMeas cfg (accxC k) (m k)

/-- The wire of the record the `k`-th head measurement writes. -/
def accxRec (k : Nat) : GExpr := .add cfg.mBase (accxC cfg st m k).base

/-- Inside a routing pair started at `s` (keys `m r … m (r+3)`): after its first `Z` reading, after
its `Z` block, after its first `X` reading, after the pair. -/
def accxZ1 (s : ACursor) (r : Nat) : ACursor := afterMeas cfg s (m r)
def accxZ (s : ACursor) (r : Nat) : ACursor := afterMeas cfg (accxZ1 cfg m s r) (m (r + 2))
def accxX1 (s : ACursor) (r : Nat) : ACursor := afterMeas cfg (accxZ cfg m s r) (m (r + 1))
def accxPairAfter (s : ACursor) (r : Nat) : ACursor :=
  afterMeas cfg (accxX1 cfg m s r) (m (r + 3))

/-- The cursors after each routing pair. -/
def accxP1 : ACursor := accxPairAfter cfg m (accxC cfg st m 6) 6
def accxP2 : ACursor := accxPairAfter cfg m (accxP1 cfg st m) 10
/-- The cursor after the whole template. -/
def accxAfter : ACursor := accxPairAfter cfg m (accxP2 cfg st m) 14

/-- A routing pair's `Z` block: both sites read in `Z`, then the frames `u^z2`, `u^pv`, `v^z1`,
`v^pu` (`CczTeleport.zBlock`'s order). -/
noncomputable def accxZBlock (s : ACursor) (r : Nat) (pu pv k1 k2 : GExpr) (u v : PFactorS) :
    BaseCom dim :=
  let M := cfg.measAnc.eval env ae
  let G := groundAxis cfg.ancBase cfg.dataOff ae env
  let Fr := fun f : PFactorS ↦ frameCom ae dim env cfg.ancBase cfg.dataOff [f]
  let Z1 := (GExpr.add cfg.mBase s.base).eval env ae
  let Z2 := (GExpr.add cfg.mBase (accxZ1 cfg m s r).base).eval env ae
  Com.useq (measurementCom dim M Z1 (G [⟨k1, .z, .anc⟩]))
    (Com.useq (measurementCom dim M Z2 (G [⟨k2, .z, .anc⟩]))
      (Com.useq (Com.meas Z2 (Fr u) Com.cskip)
        (Com.useq (Com.meas (pv.eval env ae) (Fr u) Com.cskip)
          (Com.useq (Com.meas Z1 (Fr v) Com.cskip) (Com.meas (pu.eval env ae) (Fr v) Com.cskip)))))

/-- A routing pair's `X` block: both sites read in `X`, then the frames `u^x1`, `v^x2`. -/
noncomputable def accxXBlock (s : ACursor) (r : Nat) (k1 k2 : GExpr) (u v : PFactorS) :
    BaseCom dim :=
  let M := cfg.measAnc.eval env ae
  let G := groundAxis cfg.ancBase cfg.dataOff ae env
  let Fr := fun f : PFactorS ↦ frameCom ae dim env cfg.ancBase cfg.dataOff [f]
  let X1 := (GExpr.add cfg.mBase (accxZ cfg m s r).base).eval env ae
  let X2 := (GExpr.add cfg.mBase (accxX1 cfg m s r).base).eval env ae
  Com.useq (measurementCom dim M X1 (G [⟨k1, .x, .anc⟩]))
    (Com.useq (measurementCom dim M X2 (G [⟨k2, .x, .anc⟩]))
      (Com.useq (Com.meas X1 (Fr u) Com.cskip) (Com.meas X2 (Fr v) Com.cskip)))

/-- The command one routing pair allocates to: `when c: Z block; when !c: X block`. -/
noncomputable def accxPairCom (s : ACursor) (r : Nat) (cw puw pvw k1 k2 : GExpr)
    (u v : PFactorS) : BaseCom dim :=
  Com.useq (Com.meas (cw.eval env ae) (accxZBlock cfg ae dim env m s r puw pvw k1 k2 u v)
      Com.cskip)
    (condNotCom (cw.eval env ae) (accxXBlock cfg ae dim env m s r k1 k2 u v))

/-- **One routing pair allocates to `accxPairCom`**, for distinct keys, the choice and partner
records written before the pair (keys `m ic`, `m iu`, `m iv` with indices below `r`). -/
theorem accx_pair_allocated (hm : Function.Injective m) (s : ACursor) (r ic iu iv : Nat)
    (hic : ic < r) (hiu : iu < r) (hiv : iv < r) (cw puw pvw k1 k2 : GExpr) (u v : PFactorS)
    (hc : (s.cmap.find? (fun e ↦ e.1 == m ic)).map Prod.snd = some cw)
    (hu : (s.cmap.find? (fun e ↦ e.1 == m iu)).map Prod.snd = some puw)
    (hv : (s.cmap.find? (fun e ↦ e.1 == m iv)).map Prod.snd = some pvw) :
    AllocatedAs cfg s (accxPairAfter cfg m s r) ae dim env
      (QParamPPMAST.seqAll (accxPairList m (m ic) u (m iu) v (m iv) k1 k2 r))
      (accxPairCom cfg ae dim env m s r cw puw pvw k1 k2 u v) := by
  have hne : ∀ i j : Nat, i ≠ j → (m i == m j) = false := fun i j h ↦ by
    simp [hm.eq_iff, h]
  have n20 := hne (r + 2) r (by omega)
  have n2c := hne (r + 2) ic (by omega)
  have n0c := hne r ic (by omega)
  have n2u := hne (r + 2) iu (by omega)
  have n0u := hne r iu (by omega)
  have n2v := hne (r + 2) iv (by omega)
  have n0v := hne r iv (by omega)
  have n31 := hne (r + 3) (r + 1) (by omega)
  -- the `Z` block, under `when c:`
  have z1 := meas_pauli_allocated cfg s ae dim env [⟨k1, .z, .anc⟩] (m r)
  have z2 := meas_pauli_allocated cfg (accxZ1 cfg m s r) ae dim env [⟨k2, .z, .anc⟩] (m (r + 2))
  have lz2 : ((accxZ cfg m s r).cmap.find? (fun e ↦ e.1 == m (r + 2))).map Prod.snd =
      some (.add cfg.mBase (accxZ1 cfg m s r).base) := by
    simp [accxZ, afterMeas]
  have lz1 : ((accxZ cfg m s r).cmap.find? (fun e ↦ e.1 == m r)).map Prod.snd =
      some (.add cfg.mBase s.base) := by
    simp [accxZ, accxZ1, afterMeas, n20]
  have lpv : ((accxZ cfg m s r).cmap.find? (fun e ↦ e.1 == m iv)).map Prod.snd = some pvw := by
    simp [accxZ, accxZ1, afterMeas, n2v, n0v, hv]
  have lpu : ((accxZ cfg m s r).cmap.find? (fun e ↦ e.1 == m iu)).map Prod.snd = some puw := by
    simp [accxZ, accxZ1, afterMeas, n2u, n0u, hu]
  have fz1 := AllocatedAs.condM (m (r + 2)) _ lz2
    (frame_allocated cfg (accxZ cfg m s r) ae dim env [u])
  have fz2 := AllocatedAs.condM (m iv) _ lpv (frame_allocated cfg (accxZ cfg m s r) ae dim env [u])
  have fz3 := AllocatedAs.condM (m r) _ lz1 (frame_allocated cfg (accxZ cfg m s r) ae dim env [v])
  have fz4 := AllocatedAs.condM (m iu) _ lpu (frame_allocated cfg (accxZ cfg m s r) ae dim env [v])
  have hz := AllocatedAs.condM (m ic) cw hc (z1.app (z2.app (fz1.app (fz2.app (fz3.app fz4)))))
  -- the `X` block, under `when !c:`
  have lc : ((accxZ cfg m s r).cmap.find? (fun e ↦ e.1 == m ic)).map Prod.snd = some cw := by
    simp [accxZ, accxZ1, afterMeas, n2c, n0c, hc]
  have x1 := meas_pauli_allocated cfg (accxZ cfg m s r) ae dim env [⟨k1, .x, .anc⟩] (m (r + 1))
  have x2 := meas_pauli_allocated cfg (accxX1 cfg m s r) ae dim env [⟨k2, .x, .anc⟩] (m (r + 3))
  have lx1 : ((accxPairAfter cfg m s r).cmap.find? (fun e ↦ e.1 == m (r + 1))).map Prod.snd =
      some (.add cfg.mBase (accxZ cfg m s r).base) := by
    simp [accxPairAfter, accxX1, afterMeas, n31]
  have lx2 : ((accxPairAfter cfg m s r).cmap.find? (fun e ↦ e.1 == m (r + 3))).map Prod.snd =
      some (.add cfg.mBase (accxX1 cfg m s r).base) := by
    simp [accxPairAfter, afterMeas]
  have fx1 := AllocatedAs.condM (m (r + 1)) _ lx1
    (frame_allocated cfg (accxPairAfter cfg m s r) ae dim env [u])
  have fx2 := AllocatedAs.condM (m (r + 3)) _ lx2
    (frame_allocated cfg (accxPairAfter cfg m s r) ae dim env [v])
  have hx := AllocatedAs.condNotM (m ic) cw lc (x1.app (x2.app (fx1.app fx2)))
  exact hz.app hx

/-- A routing pair keeps the lookups of the keys written before it. -/
theorem accxPairAfter_find (hm : Function.Injective m) (s : ACursor) (r i : Nat) (hi : i < r) :
    ((accxPairAfter cfg m s r).cmap.find? (fun e ↦ e.1 == m i)).map Prod.snd =
      (s.cmap.find? (fun e ↦ e.1 == m i)).map Prod.snd := by
  have hne : ∀ j, i ≠ j → (m j == m i) = false := fun j h ↦ by
    simp [hm.eq_iff, Ne.symm h]
  have e3 := hne (r + 3) (by omega)
  have e1 := hne (r + 1) (by omega)
  have e2 := hne (r + 2) (by omega)
  have e0 := hne r (by omega)
  simp [accxPairAfter, accxX1, accxZ, accxZ1, afterMeas, e3, e1, e2, e0]

variable (site : Nat → GExpr) (a b c : GExpr)

/-- The command the template's head allocates to: the preparation and the six measurements. -/
noncomputable def accxHeadCom : BaseCom dim :=
  let M := cfg.measAnc.eval env ae
  let W := fun k : Nat ↦ (accxRec cfg st m k).eval env ae
  let G := groundAxis cfg.ancBase cfg.dataOff ae env
  Com.useq (autoPrepComA cfg st ae dim env (site 0))
    (Com.useq (measurementCom dim M (W 0) (G [⟨a, .z, .q⟩, ⟨site 0, .z, .anc⟩]))
    (Com.useq (measurementCom dim M (W 1) (G [⟨b, .z, .q⟩, ⟨site 1, .z, .anc⟩]))
    (Com.useq (measurementCom dim M (W 2) (G [⟨c, .x, .q⟩, ⟨site 2, .z, .anc⟩]))
    (Com.useq (measurementCom dim M (W 3) (G [⟨site 0, .x, .anc⟩]))
    (Com.useq (measurementCom dim M (W 4) (G [⟨site 1, .x, .anc⟩]))
      (measurementCom dim M (W 5) (G [⟨site 2, .x, .anc⟩])))))))

/-- The command the tail allocates to: the three doubly guarded frames, then the readout frames. -/
noncomputable def accxTailCom : BaseCom dim :=
  let W := fun k : Nat ↦ (accxRec cfg st m k).eval env ae
  let F := fun f : PFactorS ↦ frameCom ae dim env cfg.ancBase cfg.dataOff [f]
  Com.useq (Com.meas (W 0) (Com.meas (W 1) (F ⟨c, .x, .q⟩) Com.cskip) Com.cskip)
    (Com.useq (Com.meas (W 0) (Com.meas (W 2) (F ⟨b, .z, .q⟩) Com.cskip) Com.cskip)
    (Com.useq (Com.meas (W 1) (Com.meas (W 2) (F ⟨a, .z, .q⟩) Com.cskip) Com.cskip)
    (Com.useq (Com.meas (W 3) (F ⟨a, .z, .q⟩) Com.cskip)
    (Com.useq (Com.meas (W 4) (F ⟨b, .z, .q⟩) Com.cskip)
      (Com.meas (W 5) (F ⟨c, .x, .q⟩) Com.cskip)))))

/-- The command the scoped S-ACCX template allocates to. -/
noncomputable def accxAllocCom : BaseCom dim :=
  Com.useq (accxHeadCom cfg st ae dim env m site a b c)
    (Com.useq (accxPairCom cfg ae dim env m (accxC cfg st m 6) 6 (accxRec cfg st m 0)
        (accxRec cfg st m 1) (accxRec cfg st m 2) (site 3) (site 4) ⟨b, .z, .q⟩ ⟨c, .x, .q⟩)
      (Com.useq (accxPairCom cfg ae dim env m (accxP1 cfg st m) 10 (accxRec cfg st m 1)
          (accxRec cfg st m 0) (accxRec cfg st m 2) (site 5) (site 6) ⟨a, .z, .q⟩ ⟨c, .x, .q⟩)
        (Com.useq (accxPairCom cfg ae dim env m (accxP2 cfg st m) 14 (accxRec cfg st m 2)
            (accxRec cfg st m 0) (accxRec cfg st m 1) (site 7) (site 8) ⟨a, .z, .q⟩
            ⟨b, .z, .q⟩)
          (accxTailCom cfg st ae dim env m a b c))))

/-- **The scoped S-ACCX template allocates to `accxAllocCom`**, for distinct keys. -/
theorem accx_allocated (hm : Function.Injective m) :
    AllocatedAs cfg st (accxAfter cfg st m) ae dim env
      (QParamPPMAST.seqAll (accxList site m a b c))
      (accxAllocCom cfg st ae dim env m site a b c) := by
  have hne : ∀ i j : Nat, i ≠ j → (m i == m j) = false := fun i j h ↦ by
    simp [hm.eq_iff, h]
  -- the head
  have hp := prep_autoccz_allocated cfg st ae dim env (site 0)
  have k0 := meas_pauli_allocated cfg (accxC cfg st m 0) ae dim env
    [⟨a, .z, .q⟩, ⟨site 0, .z, .anc⟩] (m 0)
  have k1 := meas_pauli_allocated cfg (accxC cfg st m 1) ae dim env
    [⟨b, .z, .q⟩, ⟨site 1, .z, .anc⟩] (m 1)
  have k2 := meas_pauli_allocated cfg (accxC cfg st m 2) ae dim env
    [⟨c, .x, .q⟩, ⟨site 2, .z, .anc⟩] (m 2)
  have k3 := meas_pauli_allocated cfg (accxC cfg st m 3) ae dim env [⟨site 0, .x, .anc⟩] (m 3)
  have k4 := meas_pauli_allocated cfg (accxC cfg st m 4) ae dim env [⟨site 1, .x, .anc⟩] (m 4)
  have k5 := meas_pauli_allocated cfg (accxC cfg st m 5) ae dim env [⟨site 2, .x, .anc⟩] (m 5)
  have l6 : ∀ k, k < 6 → ((accxC cfg st m 6).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (accxRec cfg st m k) := by
    intro k hk
    interval_cases k <;> simp [accxC, afterMeas, accxRec, hne]
  have hhead : AllocatedAs cfg st (accxC cfg st m 6) ae dim env
      (QParamPPMAST.seqAll (accxHead site m a b c)) (accxHeadCom cfg st ae dim env m site a b c) :=
    hp.app (k0.app (k1.app (k2.app (k3.app (k4.app k5)))))
  -- the routing pairs
  have q1 := accx_pair_allocated cfg ae dim env m hm (accxC cfg st m 6) 6 0 1 2 (by omega)
    (by omega) (by omega) _ _ _ (site 3) (site 4) ⟨b, .z, .q⟩ ⟨c, .x, .q⟩
    (l6 0 (by omega)) (l6 1 (by omega)) (l6 2 (by omega))
  have lp1 : ∀ k, k < 6 → ((accxP1 cfg st m).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (accxRec cfg st m k) := fun k hk ↦ by
    rw [accxP1, accxPairAfter_find cfg m hm _ 6 k (by omega)]
    exact l6 k hk
  have q2 := accx_pair_allocated cfg ae dim env m hm (accxP1 cfg st m) 10 1 0 2 (by omega)
    (by omega) (by omega) _ _ _ (site 5) (site 6) ⟨a, .z, .q⟩ ⟨c, .x, .q⟩
    (lp1 1 (by omega)) (lp1 0 (by omega)) (lp1 2 (by omega))
  have lp2 : ∀ k, k < 6 → ((accxP2 cfg st m).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (accxRec cfg st m k) := fun k hk ↦ by
    rw [accxP2, accxPairAfter_find cfg m hm _ 10 k (by omega)]
    exact lp1 k hk
  have q3 := accx_pair_allocated cfg ae dim env m hm (accxP2 cfg st m) 14 2 0 1 (by omega)
    (by omega) (by omega) _ _ _ (site 7) (site 8) ⟨a, .z, .q⟩ ⟨b, .z, .q⟩
    (lp2 2 (by omega)) (lp2 0 (by omega)) (lp2 1 (by omega))
  -- the tail: the doubly guarded frames, then the readout frames
  have lA : ∀ k, k < 6 → ((accxAfter cfg st m).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (accxRec cfg st m k) := fun k hk ↦ by
    rw [accxAfter, accxPairAfter_find cfg m hm _ 14 k (by omega)]
    exact lp2 k hk
  have d1 := AllocatedAs.condM (m 0) _ (lA 0 (by omega)) (AllocatedAs.condM (m 1) _
    (lA 1 (by omega)) (frame_allocated cfg (accxAfter cfg st m) ae dim env [⟨c, .x, .q⟩]))
  have d2 := AllocatedAs.condM (m 0) _ (lA 0 (by omega)) (AllocatedAs.condM (m 2) _
    (lA 2 (by omega)) (frame_allocated cfg (accxAfter cfg st m) ae dim env [⟨b, .z, .q⟩]))
  have d3 := AllocatedAs.condM (m 1) _ (lA 1 (by omega)) (AllocatedAs.condM (m 2) _
    (lA 2 (by omega)) (frame_allocated cfg (accxAfter cfg st m) ae dim env [⟨a, .z, .q⟩]))
  have f3 := AllocatedAs.condM (m 3) _ (lA 3 (by omega))
    (frame_allocated cfg (accxAfter cfg st m) ae dim env [⟨a, .z, .q⟩])
  have f4 := AllocatedAs.condM (m 4) _ (lA 4 (by omega))
    (frame_allocated cfg (accxAfter cfg st m) ae dim env [⟨b, .z, .q⟩])
  have f5 := AllocatedAs.condM (m 5) _ (lA 5 (by omega))
    (frame_allocated cfg (accxAfter cfg st m) ae dim env [⟨c, .x, .q⟩])
  have htail : AllocatedAs cfg (accxAfter cfg st m) (accxAfter cfg st m) ae dim env
      (QParamPPMAST.seqAll (accxTail m a b c)) (accxTailCom cfg st ae dim env m a b c) :=
    d1.app (d2.app (d3.app (f3.app (f4.app f5))))
  unfold accxList
  exact QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ hhead (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ q1 (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ q2 (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ q3 htail)))

end

end FormalRV.Descent.Passes
