import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComFF
import FormalRV.Verifier.ProofGate

/-!
# Relating the two semantics `dSem` and `Circ.denote`

This module relates the two bit-transport semantics of the same `Circ`. `Circ.denote` is
offset-free, works on `(Nat → Bool) × (Nat → Bool)` with a classical register, and carries the value
column; `dSem` (`CircMzFragment`) is one wire function plus an explicit offset and carries the
channel column, in which the measured fragment `dFrag` states its pair-channel and Hoare-triple
postconditions. The two agree on the measure-and-reset cell (`dSem_denote_agree_at_mz`) and diverge
at a genuine feed-forward `cif` (`dSem_denote_diverge_at_cif`); on the feed-forward rail, where the
record band is `denote`'s classical register, the `cif` case agrees (`ff_cif_agrees_with_denote`).
The module does not prove a full `dSem = denote` theorem: §3 shows that it is false without a side
condition tying the classical slot to the qubit wire.

## Section map

* §1: the value column cannot see a phase network (`denote_dPhase_id`), the `denote`-side
  counterpart of `pSafe_channel_id` and the reason the `.ctrl` divergence is harmless inside
  `dFrag`.
* §2: the two semantics agree on the measure-and-reset cell every Gidney2025 release is built from
  (`dSem_denote_agree_at_mz`, `dSem_denote_agree_at_mx`, `dSem_denote_agree_at_mxRz`).
* §3: they diverge at a genuine feed-forward `cif`, by an explicit witness
  (`dSem_denote_diverge_at_cif`): `dSem` reads the qubit wire `off + c`, `denote` the classical slot
  `c`; they agree when the slot matches (`dSem_denote_agree_at_cif_when_slot_matches`).
* §4: the slot/wire invariant `SlotMirrors` over the guards a circuit reads supplies §3's side
  condition (`dSem_denote_agree_at_cif_of_invariant`), and a measurement breaks it
  (`mz_breaks_slotMirrors`).
* §5: on the feed-forward rail `toBaseComFF` the measure and the guard use the same record wire, so
  the record band is `denote`'s classical register (`ff_guard_convention_matches_denote`).
* §6: the feed-forward measurement records the outcome on the record wire, establishing the mirror
  when the record band starts clear (`ff_measure_establishes_the_mirror`).
* §7: given the mirror, the feed-forward `cif` and `denote`'s `cif` take the same branch
  (`ff_cif_agrees_with_denote`).
* §8: `CircTwoRailBridge.denote_is_channel_label` needs `classicalFree`, which excludes exactly the
  measurement and feed-forward constructors treated here
  (`classicalFree_excludes_measurement_and_feedforward`).
* §9: `H` splits the rails by construction (`H_erased_by_denote_emitted_by_ff`), so the basis-state
  value column is confined to the `H`-free fragment on every rail.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.TwoSemanticsBridge

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Framework
open FormalRV.Framework.BaseCom

/-! ## §1. The value column cannot see a phase network -/

/-- **A `dPhase` circuit is the identity on `denote`'s qubit component.**

    The `denote`-side counterpart of `pSafe_channel_id`.  It is also why `dSem`'s `.ctrl` arm —
    which runs its body unconditionally, discarding the control (`CircMzFragment.lean`) — is
    sound inside `dFrag`: `dFrag` admits `.ctrl` only with an `.Rz` body, and both rails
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
      · rw [ite_eq_left hp]; exact ihx h'.1 env s
      · rw [ite_eq_right hp]; exact ihy h'.2 env s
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

/-! ## §2. They agree on the measure-and-reset cell

`Circ.mz q = measure q q ⨾ cif q (X q)` is the cell every G25 release is built from
(`mxDescending`, `gidneyModAddBack`'s flag, `powerProductRelease`).  `dSem` collapses it by
peephole to `update f q false`; `denote` runs it as a measurement followed by a classically
controlled `X`.  **They land on the same function.** -/

/-- **The agreement, at the cell that matters.**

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
    rw [ite_eq_left rfl]
    split <;> rfl
  rw [hd, hr, Nat.zero_add]
  by_cases hq : f (q.eval env aenv)
  · rw [ite_eq_left hq]
    funext j
    by_cases hj : j = q.eval env aenv
    · subst hj; simp [Function.update, hq]
    · simp [Function.update, hj]
  · rw [ite_eq_right hq]
    funext j
    by_cases hj : j = q.eval env aenv
    · subst hj; simp [Function.update, hq]
    · simp [Function.update, hj]

/-- **The X-basis release cell agrees too** — `H q ⨾ mz q`, i.e. `mxDescending`'s cell and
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

/-- **And so does the phase-fixup release cell** `mxRzCell q P` — the shape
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
  rw [ite_eq_left rfl]
  by_cases hq : f (q.eval env aenv)
  · rw [ite_eq_left hq]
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
  · rw [ite_eq_right hq]
    funext j
    by_cases hj : j = q.eval env aenv
    · subst hj; simp [Function.update, hq]
    · simp [Function.update, hj]

/-! ## §3. They diverge at a feed-forward `cif`

`dSem`'s conditional reads the qubit wire `off + c.eval` (`CircMzFragment.lean`); `denote`'s reads
the classical slot `c.eval` (`GateLang.lean`). Inside an `mz` cell the two agree (§2), because the
cell's own `measure` has just written that slot from that wire. A `cif` that is not part of such a
cell, as in `gLoop4Step`, `gUnloop3Step` and `ventCorrectAt`, reads different things in the two
semantics. -/

/-- The divergence. At a state whose qubit `0` is `false` and whose classical slot `0` is `true`,
`dSem` skips the guarded body and `denote` runs it, so they disagree on wire `1`. A general
`dSem = denote` theorem is therefore false, and a bridge needs a side condition that ties the
classical slot to the qubit wire. -/
theorem dSem_denote_diverge_at_cif :
    dSem [] 0 (Circ.cif (GExpr.lit 0) (Circ.X (GExpr.lit 1))) [] (fun _ => false) 1 = false
  ∧ (Circ.denote [] [] (Circ.cif (GExpr.lit 0) (Circ.X (GExpr.lit 1)))
      ((fun _ => false), (fun _ => true))).1 1 = true :=
  ⟨rfl, rfl⟩

/-- With the classical slot equal to the qubit wire the two semantics agree on the same cell, so the
guard convention is the only cause of the divergence. -/
theorem dSem_denote_agree_at_cif_when_slot_matches
    (aenv : ArrEnv) (env : VarEnv) (c : GExpr) (b : Circ) (f cl : Nat → Bool)
    (hmatch : cl (c.eval env aenv) = f (c.eval env aenv))
    (hbody : dSem aenv 0 b env f = (Circ.denote env aenv b (f, cl)).1) :
    dSem aenv 0 (Circ.cif c b) env f = (Circ.denote env aenv (Circ.cif c b) (f, cl)).1 := by
  show (if f (c.eval env aenv) then dSem aenv 0 b env f else f)
      = (if cl (c.eval env aenv) then Circ.denote env aenv b (f, cl) else (f, cl)).1
  rw [hmatch]
  by_cases h : f (c.eval env aenv)
  · rw [ite_eq_left h, ite_eq_left h]; exact hbody
  · rw [ite_eq_right h, ite_eq_right h]

/-! ## §4. The slot/wire invariant

`dSem` reads the qubit wire `off + c`, `denote` reads the classical slot `c`, and `cl c = f c` makes
the case agree (§3). The invariant states this for every guard a circuit reads.

`CircBaseComFF.cifGuardWires` computes that index set: every `cif` guard, through
`seq`/`ite`/`embed`/`ctrl` and all three loop forms. At `off = 0`, where the agreement theorems are
stated, `denote`'s slot `c` and `dSem`'s wire `0 + c` have the same index. -/

/-- **The invariant.**  Every guard the circuit will read has its classical slot mirroring its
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

/-- The `cif` case agrees under the invariant. This is §3's lemma with its equation at the guard
taken from `SlotMirrors`. -/
theorem dSem_denote_agree_at_cif_of_invariant
    (aenv : ArrEnv) (env : VarEnv) (c : GExpr) (b : Circ) (f cl : Nat → Bool)
    (h : SlotMirrors aenv (Circ.cif c b) env (f, cl))
    (hbody : dSem aenv 0 b env f = (Circ.denote env aenv b (f, cl)).1) :
    dSem aenv 0 (Circ.cif c b) env f = (Circ.denote env aenv (Circ.cif c b) (f, cl)).1 :=
  dSem_denote_agree_at_cif_when_slot_matches aenv env c b f cl (slotMirrors_head aenv env c b _ h)
    hbody

/-- `mz` breaks the invariant. `Circ.mz q` writes slot `q` from wire `q` and then resets wire `q` to
`|0⟩`, so afterwards the slot holds the outcome and the wire holds `false`. They disagree when the
outcome is `1`, here at `q = 0` from an all-ones qubit state.

So `SlotMirrors` is a precondition and is not preserved by a measured program. The feed-forward rail
`CircBaseComFF.toBaseComFF` uses a record band at `recBase` instead, whose wires are written once
and never reset (`RecBandDisjoint`, `RecBandClear`). -/
theorem mz_breaks_slotMirrors :
    (Circ.denote [] [] (Circ.mz (GExpr.lit 0)) ((fun _ => true), (fun _ => false))).2 0 = true
  ∧ (Circ.denote [] [] (Circ.mz (GExpr.lit 0)) ((fun _ => true), (fun _ => false))).1 0 = false :=
  ⟨rfl, rfl⟩

/-! ## §5. The feed-forward record band is `denote`'s classical register

The guard index `c` in the three lowerings:

| rail | `.measure q c` writes | `.cif c` reads | linked? |
|---|---|---|---|
| `Circ.denote` (`GateLang.lean`) | classical slot `c` | classical slot `c` | by construction |
| `toBaseComFF` (`CircBaseComFF.lean`) | record wire `recBase + c` | record wire `recBase + c` | by construction |

| `toBaseCom` | record wire `c` (`X` on 1) | record wire `c` | by construction |

`toBaseComFF`'s guard convention is `denote`'s, transported onto wires: the record band is the
classical register. -/

/-- **The FF rail links the measure to the guard at the same index.**  Reuses
    `toBaseComFF_measure` and `toBaseComFF_cif` unchanged — the content is that the two indices are
    the same expression `recBase + c.eval`, neither mentioning `off`. -/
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

/-- The plain rail records at the slot index.  Under the record-indexed lowering
    (`GateLangLower`), `measure q c` writes its outcome onto wire `c` (unshifted) and `cif c` reads
    that wire, so the plain rail links the measure to the guard at the same index, as `denote` and
    the FF rail do. -/
theorem plain_rail_records_the_slot (aenv : ArrEnv) (dim off : Nat) (env : VarEnv)
    (q c : GExpr) :
    (Circ.measure q c).toBaseCom aenv dim env off
      = some (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (c.eval env aenv))) Com.cskip) := rfl

/-! ## §6. The feed-forward measurement establishes the mirror

On the feed-forward rail the measurement writes the outcome to the record wire, which is `denote`'s
effect on the classical slot. The proof uses `CircMeasuredRailBridge.c_eval_meas_pureOf`, which
branches on the label, as `denote` does on `s.2 c`, and `CircTwoRailBridge.c_eval_embedU_pureOf`
with `f_to_vec_X_uc_eval` for the recording `X`.

The measurement applies `X` to the record wire, so it XORs the outcome in. This equals the outcome
only if the record wire starts at `false`, which is the hypothesis `RecBandClear`
(`CircBaseComFF.lean`). -/

/-- **The FF measurement records the outcome onto the record wire.**

    On a basis state, `toBaseComFF`'s measure arm leaves the record wire holding `f (off + q)` — the
    measured bit — which is exactly what `denote`'s `.measure q c` writes into classical slot `c`.

    So the record wire equals the classical slot after the measurement. -/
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

/-- Why §6 needs a clear record wire: the recording `X` XORs the outcome into the wire, so a set
wire that records a `1` becomes `0`. The theorem states only this Boolean fact. -/
theorem ff_record_without_clear_cancels :
    (!true) = false ∧ (!false) = true :=
  ⟨rfl, rfl⟩

/-! ## §7. The `cif` case agrees on the feed-forward rail

If the record wire equals the classical slot, the feed-forward `cif` and `denote`'s `cif` take the
same branch: `c_eval_meas_pureOf` branches on the label `f (recBase + c)`, `denote` on the slot
`s.2 c`, and §6 makes the two equal. -/

/-- The feed-forward `cif` agrees with `denote`'s if the record wire holds the classical slot
(`hmirror`) and the bodies agree (`hbody`). For `dSem` the same case fails (§3). -/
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

/-- The labels of §3's witness, record wire `false` and classical slot `true`, violate the mirror
hypothesis of `ff_cif_agrees_with_denote`. With these labels the two semantics take opposite
branches. -/
theorem ff_cif_needs_the_mirror :
    (fun _ : Nat => false) 0 = false ∧ (fun _ : Nat => true) 0 = true
  ∧ ((fun _ : Nat => false) 0 = (fun _ : Nat => true) 0) = False := by
  refine ⟨rfl, rfl, ?_⟩
  simp

/-! ## §8. Scope of `denote_is_channel_label`

`CircTwoRailBridge.denote_is_channel_label` joins `Circ.denote` to `Circ.toBaseCom` under two
hypotheses, `straightLine c = true` and `c.classicalFree = true`. `Circ.classicalFree` is `false` on
`.measure` and on `.cif` (`GateLang.lean`), so the theorem covers only circuits with no measurement
and no feed-forward. The Gidney 2025 gadgets that measure are outside it. §2–§7 treat the excluded
constructors.

This file does not join the two semantics for the whole program. The channel column reaches the
gadgets through their parsed-source channel theorems, for example `HoareVent.source_channel` and
`HoareTailWindow.parsed_copy_channel`. `gOnePrime` is outside the `dFrag` fragment, because
`gLoop3Step` records its X-basis release to a classical slot, so no `dFrag` pair-channel theorem
covers it. -/

/-- `classicalFree` is `false` on measurement and on feed-forward, the constructors of §2–§7, so
`denote_is_channel_label` does not apply to a circuit that contains them. -/
theorem classicalFree_excludes_measurement_and_feedforward :
    Circ.classicalFree (Circ.measure (GExpr.lit 0) (GExpr.lit 0)) = false
  ∧ Circ.classicalFree (Circ.cif (GExpr.lit 0) Circ.skip) = false
  ∧ Circ.classicalFree (Circ.mz (GExpr.lit 0)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- The fragment that `denote_is_channel_label` covers is not empty. -/
theorem classicalFree_is_inhabited :
    Circ.classicalFree (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) = true := rfl

/-! ## §9. The basis-state column is confined to the `H`-free fragment

`Circ.denote` sends `H` to the identity (`GateLang.lean`); `toBaseComFF` lowers it to a gate
(`CircBaseComFF.lean`). So a theorem `c_eval C (pureOf f) = pureOf (denote c s).1` for a circuit
with an `H` would need `H` to act trivially on the state, which it does not. The record band (§5–§7)
does not change this.

The loops `gLoop1`, `gLoop3`, `gLoop4` and `gUnloop3` contain an `H` after inlining. Their coherence
comes from the channel column, with the vent phases of `CircPairRail` (`embedU_Rz_pair`,
`ventCell_pair`, `ventCorrectAt_pair`, `ventLoop_pair`). -/

/-- **`H` splits the rails by construction.**  `denote` erases it, the FF lowering emits it.
    Both by `rfl`, so this is a fact about the definitions rather than about any particular
    state. -/
theorem H_erased_by_denote_emitted_by_ff (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv)
    (q : GExpr) (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.H q) s = s
  ∧ FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF aenv dim recBase
      (Circ.H q) env off
      = some (Com.embedU (BaseUCom.H (off + q.eval env aenv))) :=
  ⟨rfl, rfl⟩

/-- …whereas `Rz` is erased by `denote` and acts trivially on a basis state's density matrix, so
    the phase constructor is not part of the obstruction — only `H` is.  (`embedU_Rz_pair` in
    `CircPairRail` computes its pair action with the phase named.) -/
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
