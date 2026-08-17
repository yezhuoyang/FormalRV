/-
  FormalRV.Audit.Gidney2025.TwoSemanticsBridge — **M4, STEP 1: THE FIRST THEOREMS RELATING
  `dSem` AND `Circ.denote`.**

  ## The keystone this attacks

  Two bit-transport functions are in play over the SAME `Circ`, and the development's capstone joins
  them with `And.intro` only:

    * `Circ.denote` — `(Nat → Bool) × (Nat → Bool)`, offset-free, WITH a classical register.
      Carries the VALUE column (`Loop2/ShippedCallSite`, and `EndToEndSemantics`).
    * `dSem` (`CircMzFragment.lean:1373`) — ONE wire function plus an explicit offset.
      Carries the CHANNEL column: `dFrag_pair_channel` / `htriple_of_dFrag` state their
      postconditions in terms of `dSem` of the same circuit.

  Until now **no theorem related them** (`g25-two-semantics-no-arrow`). So "the shipped circuit
  computes `pyLoop2`" and "the shipped body is a pair channel" were theorems about two different
  functions of the same syntax.

  ## What this file establishes

  §1 The value column cannot see a phase network (`denote_dPhase_id`) — the `denote`-side
      counterpart of `pSafe_channel_id`, and the reason the `.ctrl` divergence below is harmless
      inside `dFrag`.
  §2 **They AGREE on the measure-and-reset cell** (`dSem_denote_agree_at_mz`) — the cell every G25
      release is built from, and the one place the two rails were most likely to part.
  §3 **They DIVERGE at a genuine feed-forward `cif`**, exhibited by an explicit witness
      (`dSem_denote_diverge_at_cif`). `dSem` reads a QUBIT wire `off + c`; `denote` reads the
      CLASSICAL slot `c`. This is the precise obstruction, no longer a prose claim.

  ⇒ The arrow is therefore available on the arithmetic/release fragment and blocked exactly at
  feed-forward. That is a much sharper statement of the keystone than "no theorem relates them",
  and it says where the remaining work is.

  ⚠ NOT claimed: a full `dSem = denote` theorem. §3 proves that is FALSE without a side condition
  tying the classical slot to the qubit wire.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.TwoSemanticsBridge

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment

/-! ## §1. THE VALUE COLUMN CANNOT SEE A PHASE NETWORK -/

/-- ★★★★★ **A `dPhase` CIRCUIT IS THE IDENTITY ON `denote`'s QUBIT COMPONENT.**

    The `denote`-side counterpart of `pSafe_channel_id`.  ★ It is also why `dSem`'s `.ctrl` arm —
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
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | prim _ _ | call _ _
  | inv _ | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro h; exact absurd h (by simp [dPhase])

/-! ## §2. ★★★★★★ THEY AGREE ON THE MEASURE-AND-RESET CELL

`Circ.mz q = measure q q ⨾ cif q (X q)` is the cell every G25 release is built from
(`mxDescending`, `gidneyModAddBack`'s flag, `powerProductRelease`).  `dSem` collapses it by
peephole to `update f q false`; `denote` runs it as a measurement followed by a classically
controlled `X`.  **They land on the same function.** -/

/-- ★★★★★★ **THE AGREEMENT, AT THE CELL THAT MATTERS.**

    ★ Note the RHS is independent of the incoming classical register `cl`: the cell's own `measure`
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

/-! ## §3. ⚠⚠⚠ AND THEY DIVERGE AT A GENUINE FEED-FORWARD `cif`

`dSem`'s conditional reads the QUBIT wire `off + c.eval` (`CircMzFragment.lean:1390`); `denote`'s
reads the CLASSICAL slot `c.eval` (`GateLang.lean:940`).  Inside an `mz` cell §2 shows this is
harmless, because the cell's own `measure` has just written that slot from that wire.  For a `cif`
that is NOT part of a cell — `gLoop4Step`'s and `gUnloop3Step`'s guards, `ventCorrectAt`,
`ventPhaseup` — the two reads are of different things and the rails part. -/

/-- ⚠★★★★★★ **THE DIVERGENCE, EXHIBITED.**  At a state whose qubit `0` is `false` and whose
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

/-- ★★ …and the divergence is ATTRIBUTABLE to the guard convention alone: with the classical slot
    AGREEING with the qubit wire, the same cell agrees. -/
theorem dSem_denote_agree_at_cif_when_slot_matches
    (aenv : ArrEnv) (env : VarEnv) (c : GExpr) (b : Circ) (f cl : Nat → Bool)
    (hmatch : cl (c.eval env aenv) = f (c.eval env aenv))
    (hbody : dSem aenv 0 b env f = (Circ.denote env aenv b (f, cl)).1) :
    dSem aenv 0 (Circ.cif c b) env f = (Circ.denote env aenv (Circ.cif c b) (f, cl)).1 := by
  show (if f (0 + c.eval env aenv) then dSem aenv 0 b env f else f)
      = (if cl (c.eval env aenv) then Circ.denote env aenv b (f, cl) else (f, cl)).1
  rw [Nat.zero_add, hmatch]
  by_cases h : f (c.eval env aenv)
  · rw [if_pos h, if_pos h]; exact hbody
  · rw [if_neg h, if_neg h]

/-! ## §4. Verifier gate -/

#verify_clean denote_dPhase_id
#verify_clean dSem_denote_agree_at_mz
#verify_clean dSem_denote_diverge_at_cif
#verify_clean dSem_denote_agree_at_cif_when_slot_matches

end FormalRV.Audit.Gidney2025.TwoSemanticsBridge
