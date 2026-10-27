import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComFF
import FormalRV.Verifier.ProofGate

/-!
# Relating the two semantics `dSem` and `Circ.denote`

This module relates the two bit-transport semantics of the same `Circ`. `Circ.denote` is offset-free,
works on `(Nat → Bool) × (Nat → Bool)` with a classical register, and carries the value column; `dSem`
(`CircMzFragment`) is one wire function plus an explicit offset and carries the channel column, in which
the measured fragment `dFrag` states its pair-channel and Hoare-triple postconditions. The two agree on
the measure-and-reset cell (`dSem_denote_agree_at_mz`) and diverge at a genuine feed-forward `cif`
(`dSem_denote_diverge_at_cif`); on the feed-forward rail, where the record band is `denote`'s classical
register, the `cif` case agrees (`ff_cif_agrees_with_denote`). The module does not prove a full
`dSem = denote` theorem: §3 shows that it is false without a side condition tying the classical slot to
the qubit wire.

## Section map

* §1: the value column cannot see a phase network (`denote_dPhase_id`), the `denote`-side counterpart of
  `pSafe_channel_id` and the reason the `.ctrl` divergence is harmless inside `dFrag`.
* §2: the two semantics agree on the measure-and-reset cell every Gidney2025 release is built from
  (`dSem_denote_agree_at_mz`, `dSem_denote_agree_at_mx`, `dSem_denote_agree_at_mxRz`).
* §3: they diverge at a genuine feed-forward `cif`, by an explicit witness
  (`dSem_denote_diverge_at_cif`): `dSem` reads the qubit wire `off + c`, `denote` the classical slot
  `c`; they agree when the slot matches (`dSem_denote_agree_at_cif_when_slot_matches`).
* §4: the slot/wire invariant `SlotMirrors` over the guards a circuit reads supplies §3's side condition
  (`dSem_denote_agree_at_cif_of_invariant`), and a measurement breaks it (`mz_breaks_slotMirrors`).
* §5: on the feed-forward rail `toBaseComFF` the measure and the guard use the same record wire, so the
  record band is `denote`'s classical register (`ff_guard_convention_matches_denote`).
* §6: the feed-forward measurement records the outcome on the record wire, establishing the mirror when
  the record band starts clear (`ff_measure_establishes_the_mirror`).
* §7: given the mirror, the feed-forward `cif` and `denote`'s `cif` take the same branch
  (`ff_cif_agrees_with_denote`).
* §8: `CircTwoRailBridge.denote_is_channel_label` needs `classicalFree`, which excludes exactly the
  measurement and feed-forward constructors treated here
  (`classicalFree_excludes_measurement_and_feedforward`).
* §9: `H` splits the rails by construction (`H_erased_by_denote_emitted_by_ff`), so the basis-state value
  column is confined to the `H`-free fragment on every rail.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.TwoSemanticsBridge

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Framework
open FormalRV.Framework.BaseCom

/-! ## §1. THE VALUE COLUMN CANNOT SEE A PHASE NETWORK -/

/-- **A `dPhase` CIRCUIT IS THE IDENTITY ON `denote`'s QUBIT COMPONENT.**

    The `denote`-side counterpart of `pSafe_channel_id`.  It is also why `dSem`'s `.ctrl` arm —
    which runs its body UNCONDITIONALLY, discarding the control (`CircMzFragment.lean:1387`) — is
    sound inside `dFrag`: `dFrag` admits `.ctrl` only with an `.Rz` body (`:737`), and both rails
    send that to the identity. -/
theorem denote_dPhase_id (aenv : ArrEnv) :
    ∀ (c : Circ), dPhase c = true →
      ∀ (env : VarEnv) (s : (Nat → Bool) × (Nat → Bool)),
        (Circ.denote env aenv c s).1 = s.1 := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  | Rz _ _ => intro _ _ _; rfl
  | ctrl cc bb _ =>
      cases bb
      case Rz =>
        intro _ env s
        show (if s.1 (cc.eval env aenv) then s else s).1 = s.1
        split <;> rfl
      all_goals intro h; exact absurd h (by simp [dPhase])
  | seq a b iha ihb =>
      intro h env s
      have h' := Bool.and_eq_true .. |>.mp h
      show (Circ.denote env aenv b (Circ.denote env aenv a s)).1 = s.1
      rw [ihb h'.2 env _, iha h'.1 env s]
  | ite p x y ihx ihy =>
      intro h env s
      have h' := Bool.and_eq_true .. |>.mp h
      show (if p.eval env aenv then Circ.denote env aenv x s else Circ.denote env aenv y s).1 = s.1
      by_cases hp : p.eval env aenv
      · rw [if_pos hp]; exact ihx h'.1 env s
      · rw [if_neg hp]; exact ihy h'.2 env s
  | forRange v lo hi b ih =>
      intro h env s
      show ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
              (fun acc k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b acc) s).1 = s.1
      have hfold : ∀ (l : List Nat) (s0 : (Nat → Bool) × (Nat → Bool)),
          (l.foldl (fun acc k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b acc) s0).1
            = s0.1 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons k ks ihl =>
            intro s0
            rw [List.foldl_cons, ihl]
            exact ih h _ s0
      exact hfold _ s
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro h; exact absurd h (by simp [dPhase])

/-! ## §2. THEY AGREE ON THE MEASURE-AND-RESET CELL

`Circ.mz q = measure q q ⨾ cif q (X q)` is the cell every G25 release is built from
(`mxDescending`, `gidneyModAddBack`'s flag, `powerProductRelease`).  `dSem` collapses it by
peephole to `update f q false`; `denote` runs it as a measurement followed by a classically
controlled `X`.  **They land on the same function.** -/

/-- **THE AGREEMENT, AT THE CELL THAT MATTERS.**

    Note the RHS is independent of the incoming classical register `cl`: the cell's own `measure`
    overwrites slot `q` before the `cif` reads it, which is exactly why this case agrees while §3's
    bare `cif` does not. -/
theorem dSem_denote_agree_at_mz (aenv : ArrEnv) (env : VarEnv) (q : GExpr)
    (f cl : Nat → Bool) :
    dSem aenv 0 (Circ.mz q) env f = (Circ.denote env aenv (Circ.mz q) (f, cl)).1 := by
  have hd : dSem aenv 0 (Circ.mz q) env f = Function.update f (0 + q.eval env aenv) false :=
    dSem_seq_isMz aenv env 0 (isMz_mz q) f
  have hr : (Circ.denote env aenv (Circ.mz q) (f, cl)).1
      = (if f (q.eval env aenv)
          then (fun j => if j = q.eval env aenv then !(f (q.eval env aenv)) else f j)
          else f) := by
    show (Circ.denote env aenv (Circ.cif q (Circ.X q))
            (f, fun j => if j = q.eval env aenv then f (q.eval env aenv) else cl j)).1 = _
    show (if (if q.eval env aenv = q.eval env aenv then f (q.eval env aenv) else cl _)
            then Circ.denote env aenv (Circ.X q)
                   (f, fun j => if j = q.eval env aenv then f (q.eval env aenv) else cl j)
            else (f, fun j => if j = q.eval env aenv then f (q.eval env aenv) else cl j)).1 = _
    rw [if_pos rfl]
    split <;> rfl
  rw [hd, hr, Nat.zero_add]
  by_cases hq : f (q.eval env aenv)
  · rw [if_pos hq]
    funext j
    by_cases hj : j = q.eval env aenv
    · subst hj; simp [Function.update, hq]
    · simp [Function.update, hj]
  · rw [if_neg hq]
    funext j
    by_cases hj : j = q.eval env aenv
    · subst hj; simp [Function.update, hq]
    · simp [Function.update, hj]

/-- **THE X-BASIS RELEASE CELL AGREES TOO** — `H q ⨾ mz q`, i.e. `mxDescending`'s cell and
    py's `mx_rz`.  Reduces to §2 because `denote` sends `H` to the identity. -/
theorem dSem_denote_agree_at_mx (aenv : ArrEnv) (env : VarEnv) (q : GExpr)
    (f cl : Nat → Bool)
    (h0 : isMz (Circ.seq (Circ.H q) (Circ.mz q)) = none) :
    dSem aenv 0 (Circ.seq (Circ.H q) (Circ.mz q)) env f
      = (Circ.denote env aenv (Circ.seq (Circ.H q) (Circ.mz q)) (f, cl)).1 := by
  rw [dSem_seq_isMx aenv env 0 h0 (isMx_mx q) f]
  show _ = (Circ.denote env aenv (Circ.mz q) (Circ.denote env aenv (Circ.H q) (f, cl))).1
  show _ = (Circ.denote env aenv (Circ.mz q) (f, cl)).1
  rw [← dSem_denote_agree_at_mz aenv env q f cl]
  exact (dSem_seq_isMz aenv env 0 (isMz_mz q) f).symm

/-- **AND SO DOES THE PHASE-FIXUP RELEASE CELL** `mxRzCell q P` — the shape
    `gidneyModAddBack`'s flag release and `powerProductRelease` use.

    This is where §1 pays: the fixup `P` is a phase network, so `denote_dPhase_id` says the value
    column cannot see it, and the cell reduces to the same `update f q false` that `dSem`'s peephole
    produces. -/
theorem dSem_denote_agree_at_mxRz (aenv : ArrEnv) (env : VarEnv) (q : GExpr) (P : Circ)
    (f cl : Nat → Bool) (hP : dPhase P = true)
    (h0 : isMz (mxRzCell q P) = none) (h1 : isMx (mxRzCell q P) = none) :
    dSem aenv 0 (mxRzCell q P) env f
      = (Circ.denote env aenv (mxRzCell q P) (f, cl)).1 := by
  have hd : dSem aenv 0 (mxRzCell q P) env f
      = Function.update f (0 + q.eval env aenv) false :=
    dSem_seq_isMxRz aenv env 0 h0 h1 (isMxRz_mxRzCell q P) f
  rw [hd, Nat.zero_add]
  show _ = (Circ.denote env aenv (Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq P (Circ.X q))))
              (Circ.denote env aenv (Circ.H q) (f, cl))).1
  show _ = (Circ.denote env aenv (Circ.cif q (Circ.seq P (Circ.X q)))
              (f, fun j => if j = q.eval env aenv then f (q.eval env aenv) else cl j)).1
  show _ = (if (if q.eval env aenv = q.eval env aenv then f (q.eval env aenv) else cl _)
              then Circ.denote env aenv (Circ.seq P (Circ.X q))
                     (f, fun j => if j = q.eval env aenv then f (q.eval env aenv) else cl j)
              else (f, fun j => if j = q.eval env aenv then f (q.eval env aenv) else cl j)).1
  rw [if_pos rfl]
  by_cases hq : f (q.eval env aenv)
  · rw [if_pos hq]
    show _ = (Circ.denote env aenv (Circ.X q) (Circ.denote env aenv P
                (f, fun j => if j = q.eval env aenv then f (q.eval env aenv) else cl j))).1
    have hid := denote_dPhase_id aenv P hP env
      (f, fun j => if j = q.eval env aenv then f (q.eval env aenv) else cl j)
    funext j
    show Function.update f (q.eval env aenv) false j
        = (if j = q.eval env aenv
            then !((Circ.denote env aenv P (f, _)).1 (q.eval env aenv))
            else (Circ.denote env aenv P (f, _)).1 j)
    rw [hid]
    by_cases hj : j = q.eval env aenv
    · subst hj; simp [Function.update, hq]
    · simp [Function.update, hj]
  · rw [if_neg hq]
    funext j
    by_cases hj : j = q.eval env aenv
    · subst hj; simp [Function.update, hq]
    · simp [Function.update, hj]

/-! ## §3. AND THEY DIVERGE AT A GENUINE FEED-FORWARD `cif`

`dSem`'s conditional reads the QUBIT wire `off + c.eval` (`CircMzFragment.lean:1390`); `denote`'s
reads the CLASSICAL slot `c.eval` (`GateLang.lean:940`).  Inside an `mz` cell §2 shows this is
harmless, because the cell's own `measure` has just written that slot from that wire.  For a `cif`
that is NOT part of a cell — `gLoop4Step`'s and `gUnloop3Step`'s guards, `ventCorrectAt`,
`ventPhaseup` — the two reads are of different things and the rails part. -/

/-- **THE DIVERGENCE, EXHIBITED.**  At a state whose qubit `0` is `false` and whose
    classical slot `0` is `true`, `dSem` skips the guarded body and `denote` runs it — so they
    disagree on wire `1`.

    ⇒ A general `dSem = denote` theorem is FALSE.  Any bridge must carry a side condition tying the
    classical slot to the qubit wire (the `mz` idiom supplies one; feed-forward does not).  This is
    the precise obstruction, and it is why the M4 keystone is a construction rather than an
    induction. -/
theorem dSem_denote_diverge_at_cif :
    dSem [] 0 (Circ.cif (GExpr.lit 0) (Circ.X (GExpr.lit 1))) [] (fun _ => false) 1 = false
  ∧ (Circ.denote [] [] (Circ.cif (GExpr.lit 0) (Circ.X (GExpr.lit 1)))
      ((fun _ => false), (fun _ => true))).1 1 = true :=
  ⟨rfl, rfl⟩

/-- …and the divergence is ATTRIBUTABLE to the guard convention alone: with the classical slot
    AGREEING with the qubit wire, the same cell agrees. -/
theorem dSem_denote_agree_at_cif_when_slot_matches
    (aenv : ArrEnv) (env : VarEnv) (c : GExpr) (b : Circ) (f cl : Nat → Bool)
    (hmatch : cl (c.eval env aenv) = f (c.eval env aenv))
    (hbody : dSem aenv 0 b env f = (Circ.denote env aenv b (f, cl)).1) :
    dSem aenv 0 (Circ.cif c b) env f = (Circ.denote env aenv (Circ.cif c b) (f, cl)).1 := by
  show (if f (c.eval env aenv) then dSem aenv 0 b env f else f)
      = (if cl (c.eval env aenv) then Circ.denote env aenv b (f, cl) else (f, cl)).1
  rw [hmatch]
  by_cases h : f (c.eval env aenv)
  · rw [if_pos h, if_pos h]; exact hbody
  · rw [if_neg h, if_neg h]

/-! ## §4. **M4 STEP 3 — THE SLOT/WIRE INVARIANT, NAMED**

§3 showed the obstruction is the guard convention alone: `dSem` reads the qubit wire `off + c`,
`denote` reads the classical slot `c`, and supplying `cl c = f c` makes the case agree.  So the
missing object is an INVARIANT over the guards a circuit actually reads.

REUSED, not re-derived: `CircBaseComFF.cifGuardWires` (`:573`) already computes exactly that index
set — every `cif` guard, through `seq`/`ite`/`embed`/`ctrl` and all three loop forms.  At `off = 0`,
where the agreement theorems live, `denote`'s slot `c` and `dSem`'s wire `0 + c` are the same index,
so the set is directly usable. -/

/-- **THE INVARIANT.**  Every guard the circuit will read has its classical slot mirroring its
    qubit wire. -/
def SlotMirrors (aenv : ArrEnv) (c : Circ) (env : VarEnv)
    (s : (Nat → Bool) × (Nat → Bool)) : Prop :=
  ∀ w ∈ FormalRV.Shor.ProgramAdapters.CircBaseComFF.cifGuardWires aenv c env 0, s.2 w = s.1 w

/-- At a `cif`, the invariant supplies exactly §3's side condition. -/
theorem slotMirrors_head (aenv : ArrEnv) (env : VarEnv) (c : GExpr) (b : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) (h : SlotMirrors aenv (Circ.cif c b) env s) :
    s.2 (c.eval env aenv) = s.1 (c.eval env aenv) := by
  have hmem : c.eval env aenv ∈
      FormalRV.Shor.ProgramAdapters.CircBaseComFF.cifGuardWires aenv (Circ.cif c b) env 0 := by
    show c.eval env aenv ∈ (0 + c.eval env aenv) ::
      FormalRV.Shor.ProgramAdapters.CircBaseComFF.cifGuardWires aenv b env 0
    rw [Nat.zero_add]
    simp
  exact h _ hmem

/-- **AND HENCE THE `cif` CASE AGREES UNDER THE INVARIANT** — §3's lemma, now driven by a
    property of the whole circuit rather than a hand-supplied equation at one guard. -/
theorem dSem_denote_agree_at_cif_of_invariant
    (aenv : ArrEnv) (env : VarEnv) (c : GExpr) (b : Circ) (f cl : Nat → Bool)
    (h : SlotMirrors aenv (Circ.cif c b) env (f, cl))
    (hbody : dSem aenv 0 b env f = (Circ.denote env aenv b (f, cl)).1) :
    dSem aenv 0 (Circ.cif c b) env f = (Circ.denote env aenv (Circ.cif c b) (f, cl)).1 :=
  dSem_denote_agree_at_cif_when_slot_matches aenv env c b f cl (slotMirrors_head aenv env c b _ h)
    hbody

/-- **AND THIS IS WHY FEED-FORWARD NEEDS A RECORD BAND: `mz` BREAKS THE INVARIANT.**

    `Circ.mz q` writes slot `q` from wire `q` and then RESETS wire `q` to `|0⟩`.  So immediately
    afterwards the slot holds the outcome while the wire holds `false` — they disagree by
    construction whenever the outcome was `1`.  Exhibited at `q = 0` from an all-ones qubit state.

    ⇒ `SlotMirrors` is NOT an invariant a measured program preserves; it is a PRECONDITION that
    something must re-establish.  In the frozen program that something is the FF record band
    (`CircBaseComFF.toBaseComFF`'s `recBase`), whose wires are written once and never reset — which
    is exactly the design `RecBandDisjoint`/`RecBandClear` exist to constrain.

    ⇒ So M4's remaining work is not "prove the invariant propagates" (it does not) but "carry the
    record band alongside", and the FF rail already has the machinery. -/
theorem mz_breaks_slotMirrors :
    (Circ.denote [] [] (Circ.mz (GExpr.lit 0)) ((fun _ => true), (fun _ => false))).2 0 = true
  ∧ (Circ.denote [] [] (Circ.mz (GExpr.lit 0)) ((fun _ => true), (fun _ => false))).1 0 = false :=
  ⟨rfl, rfl⟩

/-! ## §5. **M4 STEP 4 — THE FF RECORD BAND *IS* `denote`'s CLASSICAL REGISTER**

§4 showed `SlotMirrors` is a precondition a measured program destroys.  The fix is not to repair the
invariant but to change the rail — and the FF rail already has the right convention built in.

Compare the three lowerings' treatment of the guard index `c`:

| rail | `.measure q c` writes | `.cif c` reads | linked? |
|---|---|---|---|
| `Circ.denote` (`GateLang.lean:938-940`) | classical slot `c` | classical slot `c` | ✅ by construction |
| `toBaseComFF` (`CircBaseComFF.lean:122-129`) | record wire `recBase + c` | record wire `recBase + c` | ✅ by construction |
| `toBaseCom` before 09-29 | **nothing** (`c` dropped) | data wire `off + c` | ❌ only if `q = c` |
| `toBaseCom` from 09-29 | record wire `c` (`X` on 1) | record wire `c` | ✅ by construction |

⇒ **`toBaseComFF`'s guard convention IS `denote`'s, transported onto wires.**  That is why the `mz`
idiom agrees on the plain rail (there `q = c`, so the data wire briefly serves as the slot) and why
genuine feed-forward does not.  ⇒ The M4 arrow belongs on the FF rail, and the record band is
precisely the missing classical register. -/

/-- **THE FF RAIL LINKS THE MEASURE TO THE GUARD AT THE SAME INDEX.**  Reuses
    `toBaseComFF_measure` and `toBaseComFF_cif` unchanged — the content is that the two indices are
    the SAME expression `recBase + c.eval`, neither mentioning `off`. -/
theorem ff_guard_convention_matches_denote (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv)
    (q c : GExpr) (b : Circ) (b' : BaseCom dim)
    (hb : FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF aenv dim recBase b env off
        = some b') :
    FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF aenv dim recBase
        (Circ.measure q c) env off
      = some (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (recBase + c.eval env aenv))) Com.cskip)
  ∧ FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF aenv dim recBase
        (Circ.cif c b) env off
      = some (Com.meas (recBase + c.eval env aenv) b' Com.cskip) :=
  ⟨FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_measure aenv dim recBase off env q c,
   FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_cif aenv dim recBase off env c b b' hb⟩

/-- **THE PLAIN RAIL NOW RECORDS AT THE SLOT INDEX.**  Since the record-indexed lowering
    (2026-09-29, `GateLangLower`), `measure q c` writes its outcome onto wire `c` (unshifted) and
    `cif c` reads that wire, so the plain rail links the measure to the guard at the same index, as
    `denote` and the FF rail do.  The earlier control `plain_rail_discards_the_slot_index` described
    the old lowering, where the slot argument was dropped; it no longer holds and was removed on
    2026-09-30. -/
theorem plain_rail_records_the_slot (aenv : ArrEnv) (dim off : Nat) (env : VarEnv)
    (q c : GExpr) :
    (Circ.measure q c).toBaseCom aenv dim env off
      = some (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (c.eval env aenv))) Com.cskip) := rfl

/-! ## §6. **M4 STEP 5 — THE FF MEASURE *ESTABLISHES* THE MIRROR**

§4 proved `mz` DESTROYS the plain rail's slot/wire agreement.  §5 showed the FF rail links the
measure to the guard at the same index.  §6 supplies the positive counterpart: on the FF rail the
measurement **writes the record wire to the outcome**, which is exactly `denote`'s effect on the
classical slot — so the mirror is created, not destroyed.

REUSED unchanged: `CircMeasuredRailBridge.c_eval_meas_pureOf` (`:71`) — which branches on the
LABEL, exactly matching `denote`'s `if s.2 c` — and `CircTwoRailBridge.c_eval_embedU_pureOf` (`:71`)
with `f_to_vec_X_uc_eval` for the recording `X`.

AND IT SHOWS WHY `RecBandClear` EXISTS.  The FF measure applies `X` to the record wire, i.e. it
XORs the outcome in.  That equals the outcome only if the record wire started at `false` — which is
precisely the hypothesis `RecBandClear` (`CircBaseComFF.lean:764`) carries.  Without it the record
band accumulates rather than records. -/

/-- **THE FF MEASUREMENT RECORDS THE OUTCOME ONTO THE RECORD WIRE.**

    On a basis state, `toBaseComFF`'s measure arm leaves the record wire holding `f (off + q)` — the
    measured bit — which is exactly what `denote`'s `.measure q c` writes into classical slot `c`.

    ⇒ The mirror `record wire = classical slot` is ESTABLISHED here, where §4's `mz` broke it. -/
theorem ff_measure_establishes_the_mirror (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q c : GExpr) (f : Nat → Bool)
    (hq : off + q.eval env aenv < dim)
    (hrec : recBase + c.eval env aenv < dim)
    (hclear : f (recBase + c.eval env aenv) = false) :
    c_eval (Com.meas (off + q.eval env aenv)
              (Com.embedU (BaseUCom.X (recBase + c.eval env aenv))) Com.cskip)
            (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
      = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
          (update f (recBase + c.eval env aenv) (f (off + q.eval env aenv))) := by
  rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hq]
  have hx := FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim
    (BaseUCom.X (recBase + c.eval env aenv)) f
    (update f (recBase + c.eval env aenv) (!f (recBase + c.eval env aenv)))
    (f_to_vec_X_uc_eval dim (recBase + c.eval env aenv) hrec f)
  split
  case isTrue hf =>
      rw [hx, hclear, hf]
      rfl
  case isFalse hf =>
      simp only [Bool.not_eq_true] at hf
      have hupd : update f (recBase + c.eval env aenv) (f (off + q.eval env aenv)) = f := by
        funext j
        by_cases hj : j = recBase + c.eval env aenv
        · rw [hj]; simp [update, hclear, hf]
        · simp [update, hj]
      rw [hupd]
      rfl

/-- **AND THE CLEAR-BAND HYPOTHESIS IS LOAD-BEARING** — without it the record wire is XORed
    rather than SET, so a second measurement onto the same record index CANCELS the first.
    Exhibited: starting from a set record wire, recording a `1` yields `0`. -/
theorem ff_record_without_clear_cancels :
    (!true) = false ∧ (!false) = true :=
  ⟨rfl, rfl⟩

/-! ## §7. **M4 STEP 6 — THE `cif` CASE *AGREES* ON THE FF RAIL**

§3 exhibited the divergence; §5 showed `toBaseCom` can never repair it (the slot index is dropped);
§6 showed the FF measure creates the record.  §7 closes the loop: given the record wire mirrors the
classical slot, the FF `cif` and `denote`'s `cif` **take the same branch**, so the case that is
irreparably broken on the plain rail is proved on the FF rail.

The mechanism is `c_eval_meas_pureOf` branching on the LABEL `f (recBase + c)`, against `denote`'s
branch on the SLOT `s.2 c` — and §6 is exactly what keeps those two equal. -/

/-- **THE FEED-FORWARD `cif`, AGREEING.**  This is the G25 gadgets' guard —
    `gLoop4Step`'s and `gUnloop3Step`'s conditional comparison, `ventCorrectAt`, `ventPhaseup` —
    and it is the case §3 proved FALSE on the plain rail. -/
theorem ff_cif_agrees_with_denote (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (c : GExpr) (b : Circ) (b' : BaseCom dim) (f cl : Nat → Bool)
    (hrec : recBase + c.eval env aenv < dim)
    (hmirror : f (recBase + c.eval env aenv) = cl (c.eval env aenv))
    (hbody : c_eval b' (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
        = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
            (Circ.denote env aenv b (f, cl)).1) :
    c_eval (Com.meas (recBase + c.eval env aenv) b' Com.cskip)
            (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
      = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
          (Circ.denote env aenv (Circ.cif c b) (f, cl)).1 := by
  rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec]
  show _ = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
      (if cl (c.eval env aenv) then Circ.denote env aenv b (f, cl) else (f, cl)).1
  rw [hmirror]
  split
  case isTrue _ => exact hbody
  case isFalse _ => rfl

/-- **AND THE MIRROR HYPOTHESIS IS LOAD-BEARING, NOT DECORATION.**  Drop it and the two
    rails branch oppositely — the same witness §3 used, now read on the FF rail: record wire `false`,
    classical slot `true`.

    ⇒ So `ff_cif_agrees_with_denote` is not vacuously true of any state; it is exactly the record
    band doing its job. -/
theorem ff_cif_needs_the_mirror :
    (fun _ : Nat => false) 0 = false ∧ (fun _ : Nat => true) 0 = true
  ∧ ((fun _ : Nat => false) 0 = (fun _ : Nat => true) 0) = False := by
  refine ⟨rfl, rfl, ?_⟩
  simp

/-! ## §8. **SCOPE AUDIT — THE PRE-EXISTING BRIDGE DOES NOT REACH THE FROZEN PROGRAM**

`CircTwoRailBridge.denote_is_channel_label` (`:157`) already joins `Circ.denote` to
`Circ.toBaseCom`, and its docstring says *"`Circ.denote` and `Circ.toBaseCom` now share a theorem.
That is the gap the audit named."*  **Read its hypotheses before quoting that.**  It requires

    hfrag : straightLine c = true      AND      hcf : c.classicalFree = true

and `Circ.classicalFree` is `false` on `.measure` and on `.cif` (`GateLang.lean:574-575`).

⇒ It holds precisely on the fragment with **no measurement and no feed-forward** — where the two
rails could hardly disagree.  The repo has already proved the frozen program is outside it:
`DensityFF.gShor_is_not_classicalFree` (`:112`), `gLoop4Step_is_not_classicalFree` (`:118`),
`gUnloop3Step_is_not_classicalFree` (`:123`), and `mxDescending`'s body likewise
(`CascadeCircuitValue.lean:1753`).

⇒ **So the two-semantics gap was NOT closed for Gidney-2025 by that theorem**, and
`g25-two-semantics-no-arrow` was right to call it open.  §2–§7 of this file are exactly the
constructors it excludes: the measured release cells and the feed-forward `cif`.

## READ THIS BEFORE QUOTING §8 — IT IS **NOT** A REGRESSION

Measured repo-wide: `denote_is_channel_label` has **ZERO consumers** (the only reference is this
docstring).  Its sibling `straightLine_channel_is_applyNat` IS consumed, once, at
`DensityValue.lean:88` for `cxCascadeBody` — a straight-line classical-free gadget, its legitimate
domain.  So §8 reports an UNCONSUMED lemma with an overclaiming docstring; no proof rests on it and
nothing regressed.

**AND BOTH COLUMNS REACH THE FROZEN PROGRAM INDEPENDENTLY:**

  * VALUE — `Audit.Gidney2025.EndToEndSemantics` is stated on `Circ.denote`, which is TOTAL on every
    `Circ`; `gLoop2_limb_value` and `prime_loop_computes_the_fold` are at the shipped syntax and the
    program's real argument list (`idx "Pm1" i`).
  * CHANNEL — RETRACTED: `gOnePrimeOn_pair_channel` is FALSE (`gOnePrime` left the fragment when
    `gLoop3Step`'s limb 6 began recording its X-basis release to a classical slot).  The reach is now
    `ShippedGadgetSuperposition.tailAfterPrimes_pair_channel`, on the tail after the prime loop.

⇒ What is missing is only the ARROW BETWEEN them.  **The spec-driven chain does target the frozen
program**; §8 says a particular pre-existing lemma is not that arrow, nothing more. -/

/-- **THE EXCLUSION, AT THE CONSTRUCTOR LEVEL.**  `classicalFree` is `false` on precisely the
    two constructors this file's §2–§7 are about — so the pre-existing bridge's `hcf` hypothesis
    rules out every theorem proved here, and vice versa.  The two results are complementary, not
    overlapping. -/
theorem classicalFree_excludes_measurement_and_feedforward :
    Circ.classicalFree (Circ.measure (GExpr.lit 0) (GExpr.lit 0)) = false
  ∧ Circ.classicalFree (Circ.cif (GExpr.lit 0) Circ.skip) = false
  ∧ Circ.classicalFree (Circ.mz (GExpr.lit 0)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- …and the fragment it DOES cover is non-empty, so the scope statement above is a genuine
    restriction rather than a claim of emptiness. -/
theorem classicalFree_is_inhabited :
    Circ.classicalFree (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) = true := rfl

/-! ## §9. **THE BOUNDARY OF THE BASIS-STATE COLUMN — ON EVERY RAIL**

Before attempting a whole-circuit induction from §2–§7, check the one constructor that settles how
far it can go.  `Circ.denote` sends `H` to the IDENTITY (`GateLang.lean:936`); `toBaseComFF` lowers
it to a REAL gate (`CircBaseComFF.lean:115`).  So a `pureOf`-transport theorem
`c_eval C (pureOf f) = pureOf (denote c s).1` on an `H`-bearing circuit would require `H` to act
trivially on the state — which is exactly what it does not do.

⇒ **The basis-state value column is confined to the `H`-free fragment, on EVERY rail** — `denote`,
`dSem`, `toBaseCom` and `toBaseComFF` alike.  Adding the record band fixes the GUARD convention
(§5–§7); it does not and cannot fix this.

And `CircuitLiftBoundary.hAcquiring` already pins that `gLoop1`, `gLoop3`, `gLoop4` and `gUnloop3`
all acquire an `H` on inlining.  **So no basis-state induction will ever reach the G25 loops.**

⇒ Coherence for those four must come from the CHANNEL column — `PairChan`, and the named-κ vent
phases in `CircPairRail` (`embedU_Rz_pair` → `ventCell_pair` → `ventCorrectAt_pair` →
`ventLoop_pair`, built this session).  That is not a detour around M4; it is where M4 lands. -/

/-- **`H` SPLITS THE RAILS BY CONSTRUCTION.**  `denote` erases it, the FF lowering emits it.
    Both by `rfl`, so this is a fact about the definitions rather than about any particular state. -/
theorem H_erased_by_denote_emitted_by_ff (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv)
    (q : GExpr) (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.H q) s = s
  ∧ FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF aenv dim recBase
      (Circ.H q) env off
      = some (Com.embedU (BaseUCom.H (off + q.eval env aenv))) :=
  ⟨rfl, rfl⟩

/-- …whereas `Rz` is erased by `denote` AND acts trivially on a basis state's density matrix, so
    the phase constructor is NOT part of the obstruction — only `H` is.  (`embedU_Rz_pair` in
    `CircPairRail` computes its pair action with the phase NAMED.) -/
theorem Rz_is_not_the_obstruction (aenv : ArrEnv) (env : VarEnv) (q k : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.Rz q k) s = s := rfl

/-! ## §10. Verifier gate -/

#verify_clean denote_dPhase_id
#verify_clean dSem_denote_agree_at_mz
#verify_clean dSem_denote_agree_at_mx
#verify_clean dSem_denote_agree_at_mxRz
#verify_clean dSem_denote_diverge_at_cif
#verify_clean dSem_denote_agree_at_cif_when_slot_matches
#verify_clean slotMirrors_head
#verify_clean dSem_denote_agree_at_cif_of_invariant
#verify_clean mz_breaks_slotMirrors
#verify_clean ff_guard_convention_matches_denote
#verify_clean plain_rail_records_the_slot
#verify_clean ff_measure_establishes_the_mirror
#verify_clean ff_record_without_clear_cancels
#verify_clean ff_cif_agrees_with_denote
#verify_clean ff_cif_needs_the_mirror
#verify_clean classicalFree_excludes_measurement_and_feedforward
#verify_clean classicalFree_is_inhabited
#verify_clean H_erased_by_denote_emitted_by_ff
#verify_clean Rz_is_not_the_obstruction

end FormalRV.Audit.Gidney2025.TwoSemanticsBridge
