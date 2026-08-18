/-
  FormalRV.Shor.ProgramAdapters.CircPairFragment — **THE `dFrag` INDUCTION AT PAIR STRENGTH.**

  `CircPairRail` closes the LEAVES: the reversible fragment (§5, free from two theorems that already
  existed) and every measured cell — `.cif`, `mz`, `mx`, `mx_rz` (§6b–§6e).  This file threads them
  together through `seq`, `forRange`, `forRangeDown`, `ite` and `embed`, so the statement holds for a
  whole gadget rather than a cell.

  ## The shape

      c_eval C |f⟩⟨g| = κ f g • |dSem f⟩⟨dSem g|,      κ f f = 1

  `κ f f = 1` is what makes this a STRENGTHENING rather than a different claim: at `g = f` it
  reproduces `CircMzFragment.dFrag_channel_dSem` exactly (`pair_channel_diagonal_agrees`).  And by
  linearity the pair form carries to arbitrary superpositions, which the diagonal form provably
  cannot (`SuperpositionLift.diagonal_does_not_determine_the_channel`).

  ## ★ AND IT REACHES THE PROGRAM'S SUPERPOSITION SOURCE

  §5c/§5d close the last structural gap.   opens with a Hadamard band, which is NOT
   — but it is a PREFIX, and  shows one  sends a  to a 
  over , so the band is a fold of that step and the index type carries it (no 
  bookkeeping).   states the composition on the FROZEN SYNTAX
  , with  supplying the lowering.

  ## The reuse

  Every case delegates.  The six reversible leaf constructors go to `dRev_pair_channel` through one
  helper; the three `seq` cells go to `mzChan_pair` / `mxChanX_pair` / `mxRzCell_pair`; `.cif` goes
  to `cif_pair_channel`; `seq` and the loops go to `isPair_useq` / `isPair_foldl`, whose engine is
  `pair_useq`.  The case ANALYSIS is transcribed from `dFrag_channel_dSem` — the same recognisers,
  the same `dSafe` destructuring — so the two inductions cannot drift apart.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.CircPairFragment

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge
  (mzChan mz_toBaseCom' mxChanX mxCell_toBaseCom)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open Matrix

/-! ## §1. `IsPair` — a lowered command's pair action, with the label map named -/

/-- `C` acts on every `|f⟩⟨g|` as a coefficient times `|π f⟩⟨π g|`, and is the IDENTITY coefficient
    on the diagonal.

    ★ `κ` is existential on purpose: the composition rules build it, and pinning it would force every
    caller to carry a phase bookkeeping it does not need.  What is NOT existential is `κ f f = 1` —
    that is the anti-vacuity anchor, and it is what makes §4's diagonal agreement provable. -/
def IsPair (dim : Nat) (C : BaseCom dim) (π : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∃ κ : (Nat → Bool) → (Nat → Bool) → ℂ, (∀ f, κ f f = 1) ∧
    ∀ f g, c_eval C (outerOf dim f g) = κ f g • outerOf dim (π f) (π g)

/-- `cskip` is the identity pair channel. -/
theorem isPair_cskip (dim : Nat) : IsPair dim Com.cskip id :=
  ⟨fun _ _ => 1, fun _ => rfl, fun _ _ => (one_smul _ _).symm⟩

/-- **★★★★★ THE `seq` RULE.**  Coefficients multiply, labels compose, and `κ f f = 1` is preserved
    because `1 * 1 = 1`. -/
theorem isPair_useq (dim : Nat) (A B : BaseCom dim) (πA πB : (Nat → Bool) → (Nat → Bool))
    (hA : IsPair dim A πA) (hB : IsPair dim B πB) :
    IsPair dim (Com.useq A B) (fun f => πB (πA f)) := by
  obtain ⟨κA, hA1, hAv⟩ := hA
  obtain ⟨κB, hB1, hBv⟩ := hB
  refine ⟨fun f g => κA f g * κB (πA f) (πA g), fun f => ?_, fun f g => ?_⟩
  · show κA f f * κB (πA f) (πA f) = 1
    rw [hA1 f, hB1 (πA f), one_mul]
  · exact pair_useq dim A B κA κB πA πB hAv hBv f g

/-- **★★★★★ THE FOLD RULE.**  A `useq`-fold of pair channels is a pair channel whose label map is the
    corresponding fold — matching `dSem`'s own `foldl` on loops exactly.

    ★ This is the one structural ingredient `CircPairRail` did not already supply, and it is six
    lines because `isPair_useq` does the work. -/
theorem isPair_foldl (dim : Nat) (cell : Nat → BaseCom dim)
    (πc : Nat → (Nat → Bool) → (Nat → Bool)) :
    ∀ (l : List Nat), (∀ k ∈ l, IsPair dim (cell k) (πc k)) →
      ∀ (acc : BaseCom dim) (πa : (Nat → Bool) → (Nat → Bool)), IsPair dim acc πa →
        IsPair dim (l.foldl (fun a k => Com.useq a (cell k)) acc)
          (fun f => l.foldl (fun g k => πc k g) (πa f)) := by
  intro l
  induction l with
  | nil => intro _ acc πa hacc; exact hacc
  | cons k ks ih =>
      intro h acc πa hacc
      exact ih (fun j hj => h j (List.mem_cons_of_mem k hj)) _ _
        (isPair_useq dim acc (cell k) πa (πc k) hacc (h k List.mem_cons_self))

/-! ## §2. `PairChan` — the same statement, at the `Circ` level -/

/-- A syntactic gadget lowers, and its lowering is a pair channel whose label map is `dSem`.

    ⚠ Lowerability is IN the judgement, so an unexpanded `.call` cannot satisfy it — the same
    discipline `HoareDensity.HTriple` uses. -/
def PairChan (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (c : Circ) : Prop :=
  ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
    ∧ IsPair dim C (fun f => dSem aenv off c env f)

/-- ★★★★ **THE REVERSIBLE LEAVES, IN ONE LINE.**  `dRev_pair_channel` already gives the phase; this
    just repackages it, and it discharges six of the induction's constructors. -/
theorem pairChan_of_dRev (dim : Nat) (hd : 0 < dim) (c : Circ) (hrev : dRev c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hs : dSafe dim off c env aenv) :
    PairChan dim aenv env off c := by
  obtain ⟨C, ω, hC, hmod, hpair⟩ := dRev_pair_channel dim hd c hrev aenv env off hs
  exact ⟨C, hC, ⟨fun f g => ω f * star (ω g), hmod, hpair⟩⟩

/-! ## §3. ★★★★★★ THE INDUCTION -/

/-- **★★★★★★ EVERY `dFrag` GADGET HAS A PAIR CHANNEL, AT ∀ WIDTH, OFFSET AND ENVIRONMENT.**

    `c_eval C |f⟩⟨g| = κ f g • |dSem f⟩⟨dSem g|` with `κ f f = 1`.

    ★ Case for case this mirrors `CircMzFragment.dFrag_channel_dSem`: the same three recognisers, the
    same `dSafe` destructuring, the same `dPhase` extraction in the `mx_rz` arm.  What changes is
    only the leaf supplied — `CircPairRail`'s pair version instead of the `pureOf` version.

    ⚠ Scope, unchanged from the diagonal column: `dFrag` excludes a bare `.H`, every `.call` and
    every `.inv`.  So this does not reach `gApproxModexp`'s Hadamard mask, and
    `ShippedGadgetSuperposition` records that boundary on the shipped program. -/
theorem dFrag_pair_channel (dim : Nat) (hd : 0 < dim) :
    ∀ c : Circ, dFrag c = true →
      ∀ (aenv : ArrEnv) (env : VarEnv) (off : Nat), dSafe dim off c env aenv →
        PairChan dim aenv env off c := by
  classical
  intro c
  induction c with
  | skip => intro _ aenv env off hs; exact pairChan_of_dRev dim hd _ rfl aenv env off hs
  | X q => intro _ aenv env off hs; exact pairChan_of_dRev dim hd _ rfl aenv env off hs
  | CX a b => intro _ aenv env off hs; exact pairChan_of_dRev dim hd _ rfl aenv env off hs
  | CCX a b c => intro _ aenv env off hs; exact pairChan_of_dRev dim hd _ rfl aenv env off hs
  | Rz q k => intro _ aenv env off hs; exact pairChan_of_dRev dim hd _ rfl aenv env off hs
  | ctrl q bb _ =>
      cases bb
      case Rz t k =>
          intro _ aenv env off hs; exact pairChan_of_dRev dim hd _ rfl aenv env off hs
      all_goals intro hfrag _ _ _ _; exact absurd hfrag (by simp [dFrag])
  | cif cc bb ihb =>
      intro hfrag aenv env off hs
      have hsb : off + cc.eval env aenv < dim ∧ dSafe dim off bb env aenv := hs
      obtain ⟨B, hB, κB, hB1, hBv⟩ := ihb hfrag aenv env off hsb.2
      refine ⟨Com.meas (off + cc.eval env aenv) B Com.cskip,
        cif_lowers_to_meas dim aenv env off cc bb B hB,
        ⟨cifKappa (off + cc.eval env aenv) κB, fun f => cifKappa_diagonal _ κB hB1 f, fun f g => ?_⟩⟩
      exact cif_pair_channel dim _ hsb.1 B _ κB hBv f g
  | seq a b iha ihb =>
      intro hfrag aenv env off hs
      cases hmz : isMz (Circ.seq a b) with
      | some q =>
          have hcell : Circ.seq a b = Circ.mz q := isMz_eq_some hmz
          have hj : off + q.eval env aenv < dim := by
            have h0 : (match isMz (Circ.seq a b) with
                    | some r => off + r.eval env aenv < dim
                    | none => _) := hs
            rw [hmz] at h0; exact h0
          refine ⟨mzChan dim (off + q.eval env aenv), by rw [hcell]; exact mz_toBaseCom' ..,
            ⟨fun f g => if f (off + q.eval env aenv) = g (off + q.eval env aenv) then 1 else 0,
             fun f => by simp, fun f g => ?_⟩⟩
          simp only [dSem_seq_isMz aenv env off hmz, ← update_eq_funUpdate]
          exact mzChan_pair dim _ hj f g
      | none =>
        cases hmx : isMx (Circ.seq a b) with
        | some q =>
            have hcell : Circ.seq a b = Circ.seq (Circ.H q) (Circ.mz q) := isMx_eq_some hmx
            have hj : off + q.eval env aenv < dim := by
              have h0 : (match isMz (Circ.seq a b) with
                      | some r => off + r.eval env aenv < dim
                      | none =>
                        match isMx (Circ.seq a b) with
                        | some r => off + r.eval env aenv < dim
                        | none => _) := hs
              rw [hmz, hmx] at h0; exact h0
            refine ⟨mxChanX dim (off + q.eval env aenv),
              by rw [hcell]; exact mxCell_toBaseCom ..,
              ⟨fun f g => if f (off + q.eval env aenv) = g (off + q.eval env aenv) then 1 else 0,
               fun f => by simp, fun f g => ?_⟩⟩
            simp only [dSem_seq_isMx aenv env off hmz hmx, ← update_eq_funUpdate]
            exact mxChanX_pair dim _ hj f g
        | none =>
          cases hmxrz : isMxRz (Circ.seq a b) with
          | some qP =>
              obtain ⟨q, P⟩ := qP
              have hcell : Circ.seq a b = mxRzCell q P := isMxRz_eq_some hmxrz
              have hbits : off + q.eval env aenv < dim ∧ pSafe dim off P env aenv := by
                have h0 : (match isMz (Circ.seq a b) with
                        | some r => off + r.eval env aenv < dim
                        | none =>
                          match isMx (Circ.seq a b) with
                          | some r => off + r.eval env aenv < dim
                          | none =>
                            match isMxRz (Circ.seq a b) with
                            | some (r, R) => off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                            | none => _) := hs
                rw [hmz, hmx, hmxrz] at h0; exact h0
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
              obtain ⟨C, ω, hC, hmod, hpair⟩ :=
                mxRzCell_pair dim hd aenv env off q P hP hbits.1 hbits.2
              refine ⟨C, by rw [hcell]; exact hC,
                ⟨fun f g => (1 / 2 : ℂ) * (1 + (if f (off + q.eval env aenv) then (-1 : ℂ) else 1)
                    * (if g (off + q.eval env aenv) then (-1 : ℂ) else 1)
                    * (ω (update f (off + q.eval env aenv) true)
                       * star (ω (update g (off + q.eval env aenv) true)))),
                 fun f => ?_, fun f g => ?_⟩⟩
              · simp only [hmod (update f (off + q.eval env aenv) true)]
                cases hfj : f (off + q.eval env aenv) <;> simp [hfj] <;> ring
              · simp only [dSem_seq_isMxRz aenv env off hmz hmx hmxrz, ← update_eq_funUpdate]
                exact hpair f g
          | none =>
              have hab : dFrag a = true ∧ dFrag b = true := by
                have h : ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
                  || (match isMxRz (Circ.seq a b) with | some (_, P) => dPhase P | none => false)
                  || (dFrag a && dFrag b)) = true := hfrag
                rw [hmz, hmx, hmxrz] at h
                simpa using h
              have hsab : dSafe dim off a env aenv ∧ dSafe dim off b env aenv := by
                have h0 : (match isMz (Circ.seq a b) with
                        | some r => off + r.eval env aenv < dim
                        | none =>
                          match isMx (Circ.seq a b) with
                          | some r => off + r.eval env aenv < dim
                          | none =>
                            match isMxRz (Circ.seq a b) with
                            | some (r, R) => off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                            | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := hs
                rw [hmz, hmx, hmxrz] at h0; exact h0
              obtain ⟨A, hA, hAp⟩ := iha hab.1 aenv env off hsab.1
              obtain ⟨B, hB, hBp⟩ := ihb hab.2 aenv env off hsab.2
              refine ⟨Com.useq A B, ?_, ?_⟩
              · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
                    | some x, some y => some (Com.useq x y) | _, _ => none) = _
                rw [hA, hB]
              · have := isPair_useq dim A B _ _ hAp hBp
                obtain ⟨κ, h1, hv⟩ := this
                exact ⟨κ, h1, fun f g => by
                  simp only [dSem_seq_none aenv env off hmz hmx hmxrz]
                  exact hv f g⟩
  | ite p x y ihx ihy =>
      intro hfrag aenv env off hs
      have h' := Bool.and_eq_true .. |>.mp hfrag
      by_cases hp : p.eval env aenv
      · have hsx : dSafe dim off x env aenv := by
          have h0 : (if p.eval env aenv then dSafe dim off x env aenv
                     else dSafe dim off y env aenv) := hs
          rwa [if_pos hp] at h0
        obtain ⟨C, hC, κ, h1, hv⟩ := ihx h'.1 aenv env off hsx
        refine ⟨C, ?_, ⟨κ, h1, fun f g => ?_⟩⟩
        · show (if p.eval env aenv then x.toBaseCom aenv dim env off
                else y.toBaseCom aenv dim env off) = _
          rw [if_pos hp]; exact hC
        · rw [hv f g]
          show _ = κ f g • outerOf dim
            (if p.eval env aenv then dSem aenv off x env f else dSem aenv off y env f)
            (if p.eval env aenv then dSem aenv off x env g else dSem aenv off y env g)
          rw [if_pos hp, if_pos hp]
      · have hsy : dSafe dim off y env aenv := by
          have h0 : (if p.eval env aenv then dSafe dim off x env aenv
                     else dSafe dim off y env aenv) := hs
          rwa [if_neg hp] at h0
        obtain ⟨C, hC, κ, h1, hv⟩ := ihy h'.2 aenv env off hsy
        refine ⟨C, ?_, ⟨κ, h1, fun f g => ?_⟩⟩
        · show (if p.eval env aenv then x.toBaseCom aenv dim env off
                else y.toBaseCom aenv dim env off) = _
          rw [if_neg hp]; exact hC
        · rw [hv f g]
          show _ = κ f g • outerOf dim
            (if p.eval env aenv then dSem aenv off x env f else dSem aenv off y env f)
            (if p.eval env aenv then dSem aenv off x env g else dSem aenv off y env g)
          rw [if_neg hp, if_neg hp]
  | forRange v lo hi bb ih =>
      intro hfrag aenv env off hs
      have hs' : 0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
          dSafe dim off bb ((v, lo.eval env aenv + k) :: env) aenv := hs
      have hex : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
          PairChan dim aenv ((v, lo.eval env aenv + k) :: env) off bb :=
        fun k hk => ih hfrag aenv _ off (hs'.2 k hk)
      choose cell hcell hpair using
        (fun k (hk : k < hi.eval env aenv - lo.eval env aenv) => hex k hk)
      classical
      let CELL : Nat → BaseCom dim := fun k =>
        if hk : k < hi.eval env aenv - lo.eval env aenv then cell k hk else Com.cskip
      let PI : Nat → (Nat → Bool) → (Nat → Bool) := fun k f =>
        dSem aenv off bb ((v, lo.eval env aenv + k) :: env) f
      have hCELL : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
          bb.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (CELL k) := by
        intro k hk; simp only [CELL, dif_pos hk]; exact hcell k hk
      have hCELLp : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
          IsPair dim (CELL k) (PI k) := by
        intro k hk
        have hk' := List.mem_range.mp hk
        simp only [CELL, dif_pos hk']
        exact hpair k hk'
      refine ⟨(List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun a k => Com.useq a (CELL k)) Com.cskip,
        toBaseCom_forRange_foldl_mem dim aenv env off v lo hi bb CELL hCELL, ?_⟩
      have := isPair_foldl dim CELL PI (List.range (hi.eval env aenv - lo.eval env aenv))
        hCELLp Com.cskip id (isPair_cskip dim)
      obtain ⟨κ, h1, hv⟩ := this
      exact ⟨κ, h1, fun f g => hv f g⟩
  | forRangeDown v hi bb ih =>
      intro hfrag aenv env off hs
      have hs' : 0 < dim ∧ ∀ k, k < hi.eval env aenv →
          dSafe dim off bb ((v, k) :: env) aenv := hs
      have hex : ∀ k, k < hi.eval env aenv → PairChan dim aenv ((v, k) :: env) off bb :=
        fun k hk => ih hfrag aenv _ off (hs'.2 k hk)
      choose cell hcell hpair using (fun k (hk : k < hi.eval env aenv) => hex k hk)
      classical
      let CELL : Nat → BaseCom dim := fun k =>
        if hk : k < hi.eval env aenv then cell k hk else Com.cskip
      let PI : Nat → (Nat → Bool) → (Nat → Bool) := fun k f =>
        dSem aenv off bb ((v, k) :: env) f
      have hCELL : ∀ k, k < hi.eval env aenv →
          bb.toBaseCom aenv dim ((v, k) :: env) off = some (CELL k) := by
        intro k hk; simp only [CELL, dif_pos hk]; exact hcell k hk
      have hCELLp : ∀ k ∈ (List.range (hi.eval env aenv)).reverse,
          IsPair dim (CELL k) (PI k) := by
        intro k hk
        have hk' := List.mem_range.mp (List.mem_reverse.mp hk)
        simp only [CELL, dif_pos hk']
        exact hpair k hk'
      refine ⟨((List.range (hi.eval env aenv)).reverse).foldl
        (fun a k => Com.useq a (CELL k)) Com.cskip,
        toBaseCom_forRangeDown_foldl_mem dim aenv env off v hi bb CELL hCELL, ?_⟩
      obtain ⟨κ, h1, hv⟩ := isPair_foldl dim CELL PI
        ((List.range (hi.eval env aenv)).reverse) hCELLp Com.cskip id (isPair_cskip dim)
      exact ⟨κ, h1, fun f g => hv f g⟩
  | embed o bb ih =>
      intro hfrag aenv env off hs
      obtain ⟨C, hC, hp⟩ := ih hfrag aenv env (off + o.eval env aenv) hs
      exact ⟨C, hC, hp⟩
  | H _ | measure _ _ | prim _ _ | call _ _ | inv _ | forRangeH _ _ _ _ =>
      intro hfrag; exact absurd hfrag (by simp [dFrag])

/-! ## §4. ★★ THE DIAGONAL IS RECOVERED — so §3 is a strengthening, not a different claim -/

/-- **★★★★★ AT `g = f`, §3 IS `dFrag_channel_dSem` VERBATIM.**  `κ f f = 1` is exactly what makes
    this work, which is why it is a field of `IsPair` rather than a remark. -/
theorem pair_channel_diagonal_agrees (dim : Nat) (hd : 0 < dim) (c : Circ) (hfrag : dFrag c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hs : dSafe dim off c env aenv) :
    ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
      ∧ ∀ f, c_eval C (pureOf dim f) = pureOf dim (dSem aenv off c env f) := by
  obtain ⟨C, hC, κ, h1, hv⟩ := dFrag_pair_channel dim hd c hfrag aenv env off hs
  refine ⟨C, hC, fun f => ?_⟩
  rw [← outerOf_self, hv f f, h1 f, one_smul, outerOf_self]

/-! ## §5. ★★★★★★ THE PAYOFF — ARBITRARY SUPERPOSITIONS, THROUGH A WHOLE GADGET -/

/-- **★★★★★★ A `dFrag` GADGET TRANSPORTS AN ARBITRARY SUPERPOSITION.**

    Input `∑ x ∈ S, α x • |F x⟩`; output the corresponding sum over `dSem`-relabelled branches, with
    each PAIR of branches weighted by `κ`.

    ⚠ Read the statement honestly: unlike `CircPairRail.dRev_superposition`, `κ` here is NOT a pure
    phase.  A measured gadget genuinely destroys some coherence — `κ = 0` on blocks a release cell
    dephases — and this theorem says exactly which, rather than pretending it does not happen.
    `κ f f = 1` guarantees every branch's own weight is preserved. -/
theorem dFrag_superposition (dim : Nat) (hd : 0 < dim) (c : Circ) (hfrag : dFrag c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hs : dSafe dim off c env aenv)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    ∃ (C : BaseCom dim) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      c.toBaseCom aenv dim env off = some C
      ∧ (∀ f, κ f f = 1)
      ∧ c_eval C (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y))
          = ∑ x ∈ S, ∑ y ∈ S,
              ((α x * star (α y)) * κ (F x) (F y))
                • outerOf dim (dSem aenv off c env (F x)) (dSem aenv off c env (F y)) := by
  obtain ⟨C, hC, κ, h1, hv⟩ := dFrag_pair_channel dim hd c hfrag aenv env off hs
  refine ⟨C, κ, hC, h1, ?_⟩
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [c_eval_smul, hv (F x) (F y), smul_smul]

/-! ## §5b. ★★★★★ REACHING THE PROGRAM'S SUPERPOSITION SOURCE

`gApproxModexp`'s first statement is a Hadamard band on the accumulator's value wires — NOT `dFrag`,
so §3 cannot include it (`DensityParametric` §22).  But it does not need to: the band is a PREFIX.
§5b names that composition, so what remains is one closed-form computation rather than a gap of
unknown shape. -/

/-- **★★★★★ WHATEVER PREPARES A SUPERPOSITION, THE FRAGMENT CARRIES IT.**

    If a prefix `A` turns the machine's initial state into `∑ α x • |F x⟩`, then `A ; c` for any
    `dFrag` gadget `c` produces the `dSem`-relabelled superposition with the pair weights `κ`.

    ⇒ So the residual obligation for the top level is exactly `hA` — a closed form for the Hadamard
    band — and nothing else.  That is a computation, not a missing theory. -/
theorem prefix_then_dFrag (dim : Nat) (hd : 0 < dim) (A : BaseCom dim) (c : Circ)
    (hfrag : dFrag c = true) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hs : dSafe dim off c env aenv)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) (ρ0 : DensityMat dim)
    (hA : c_eval A ρ0 = ∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) :
    ∃ (C : BaseCom dim) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      c.toBaseCom aenv dim env off = some C
      ∧ (∀ f, κ f f = 1)
      ∧ c_eval (Com.useq A C) ρ0
          = ∑ x ∈ S, ∑ y ∈ S, ((α x * star (α y)) * κ (F x) (F y))
              • outerOf dim (dSem aenv off c env (F x)) (dSem aenv off c env (F y)) := by
  obtain ⟨C, κ, hC, h1, hv⟩ := dFrag_superposition dim hd c hfrag aenv env off hs S α F
  refine ⟨C, κ, hC, h1, ?_⟩
  show c_eval C (c_eval A ρ0) = _
  rw [hA]; exact hv

/-- **★★★★★ ONE HADAMARD ALREADY PRODUCES A `superOf`.**  On a basis state, `H` at wire `j` gives the
    two-branch superposition `(√2/2)|f[j:=0]⟩ + ε_f(√2/2)|f[j:=1]⟩` — written in exactly the double-sum
    form `prefix_then_dFrag` consumes.

    ⇒ So the band's closed form is an INDUCTION over the band's wires with this as its step, and the
    shape of `hA` is confirmed rather than assumed.  ⚠ That induction is not done here. -/
theorem embedU_H_is_a_superposition (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim) (pureOf dim f)
      = ∑ x ∈ (Finset.univ : Finset Bool), ∑ y ∈ (Finset.univ : Finset Bool),
          ((if x then (if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)
              else (Real.sqrt 2 / 2 : ℂ))
            * star (if y then (if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)
              else (Real.sqrt 2 / 2 : ℂ)))
            • outerOf dim (update f j x) (update f j y) := by
  have hs : (Real.sqrt 2 / 2 : ℂ) * star (Real.sqrt 2 / 2 : ℂ) = 1 / 2 :=
    FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
  rw [← outerOf_self, embedU_H_outer dim j hj f f]
  simp only [Fintype.sum_bool, star_mul', if_true, if_false]
  cases hf : f j <;>
    simp [hf, hs, FormalRV.Shor.MeasuredANDUncompute.star_sqrt2_half,
      FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_self] <;>
    ring_nf <;> module

/-! ## §5c. ★★★★★★ THE HADAMARD BAND, IN CLOSED FORM

§5b reduced the top level to ONE hypothesis: the band as a `superOf`.  §5c discharges it.

★ The move is to keep the statement inside `superOf` rather than compute a `2^W`-term sum: applying
one `H` to a `superOf` gives a `superOf` over `ι × Bool` (`superOf_H_step`), so the band is a FOLD of
that step — the same shape as `isPair_foldl`, and the index type grows with the band instead of being
guessed in advance. -/

/-- The amplitude one `H` contributes to each branch: `√2/2` on the `0` branch and `±√2/2` on the `1`
    branch, the sign being the input bit.  ⇒ Naming it makes `embedU_H_outer`'s four coefficients one
    uniform expression, which is what lets §5c's regrouping be a `Finset` identity. -/
noncomputable def hCoef (j : Nat) (h : Nat → Bool) (b : Bool) : ℂ :=
  if b then (if h j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ) else (Real.sqrt 2 / 2 : ℂ)

/-- `embedU_H_outer`, with its four coefficients written uniformly as `hCoef`. -/
theorem embedU_H_outer_sum (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim) (outerOf dim f g)
      = ∑ b : Bool, ∑ c : Bool,
          (hCoef j f b * star (hCoef j g c)) • outerOf dim (update f j b) (update g j c) := by
  have hs : (Real.sqrt 2 / 2 : ℂ) * star (Real.sqrt 2 / 2 : ℂ) = 1 / 2 :=
    FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
  have hstar : ∀ p : Bool, star ((if p then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ))
      = (if p then (-1 : ℂ) else 1) * star (Real.sqrt 2 / 2 : ℂ) := by
    intro p; cases p <;> simp
  have e2 : (Real.sqrt 2 / 2 : ℂ) *
      ((if g j then (-1 : ℂ) else 1) * star (Real.sqrt 2 / 2 : ℂ))
      = (if g j then (-1 : ℂ) else 1) * (1 / 2) := by
    rw [← mul_assoc, mul_comm (Real.sqrt 2 / 2 : ℂ) (if g j then (-1 : ℂ) else 1), mul_assoc, hs]
  have e3 : ((if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)) *
      star (Real.sqrt 2 / 2 : ℂ) = (if f j then (-1 : ℂ) else 1) * (1 / 2) := by
    rw [mul_assoc, hs]
  have e4 : ((if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)) *
      ((if g j then (-1 : ℂ) else 1) * star (Real.sqrt 2 / 2 : ℂ))
      = (if f j then (-1 : ℂ) else 1) * (if g j then (-1 : ℂ) else 1) * (1 / 2) := by
    rw [mul_mul_mul_comm, hs]
  have hsum : ∀ (T : Bool → Bool → DensityMat dim), (∑ b : Bool, ∑ c : Bool, T b c)
      = T false false + T false true + (T true false + T true true) := by
    intro T; simp only [Fintype.sum_bool]; abel
  rw [hsum, embedU_H_outer dim j hj f g]
  simp only [hCoef, if_true, if_false, Bool.false_eq_true, reduceIte]
  rw [hstar (g j), hs, e2, e3, e4]

/-- **★★★★★★ ONE `H` TAKES A SUPERPOSITION TO A SUPERPOSITION.**  The branch set doubles — `ι` becomes
    `ι × Bool` — and each amplitude picks up `hCoef`.

    ★ No `2^W` bookkeeping: the index type carries the band, so the statement is closed under the
    step and §5c's fold is an ordinary list induction. -/
theorem superOf_H_step (dim j : Nat) (hj : j < dim) {ι : Type} (S : Finset ι)
    (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim) (superOf dim S α F)
      = superOf dim (S ×ˢ (Finset.univ : Finset Bool))
          (fun p => α p.1 * hCoef j (F p.1) p.2)
          (fun p => update (F p.1) j p.2) := by
  classical
  show c_eval _ (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) = _
  rw [c_eval_finset_sum]
  have hL : ∀ x ∈ S,
      c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim)
          (∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y))
        = ∑ y ∈ S, ∑ b : Bool, ∑ c : Bool,
            ((α x * hCoef j (F x) b) * star (α y * hCoef j (F y) c))
              • outerOf dim (update (F x) j b) (update (F y) j c) := by
    intro x _
    rw [c_eval_finset_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [c_eval_smul, embedU_H_outer_sum dim j hj (F x) (F y), Finset.smul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [smul_smul, star_mul']
    congr 1
    ring
  rw [Finset.sum_congr rfl hL]
  show _ = ∑ p ∈ S ×ˢ (Finset.univ : Finset Bool), ∑ q ∈ S ×ˢ (Finset.univ : Finset Bool), _
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_product]

/-- **★★★★★★ A WHOLE HADAMARD BAND IS A SUPERPOSITION.**  Any `useq`-fold of `H`s over in-range
    wires, applied to something that is already a `superOf`, yields a `superOf`.

    ★ Reuse, not scratch: the engine is `superOf_H_step`, and the induction is the same three-line
    list fold as `isPair_foldl`. -/
theorem foldl_H_superOf (dim : Nat) (w : Nat → Nat) (rho0 : DensityMat dim) :
    ∀ (l : List Nat), (∀ k ∈ l, w k < dim) →
      ∀ (ι : Type) (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) (acc : BaseCom dim),
        c_eval acc rho0 = superOf dim S α F →
        ∃ (ι2 : Type) (S2 : Finset ι2) (α2 : ι2 → ℂ) (F2 : ι2 → (Nat → Bool)),
          c_eval (l.foldl (fun a k => Com.useq a
              (Com.embedU (FormalRV.Framework.BaseUCom.H (w k)))) acc) rho0
            = superOf dim S2 α2 F2 := by
  intro l
  induction l with
  | nil => intro _ ι S α F acc hacc; exact ⟨ι, S, α, F, hacc⟩
  | cons k ks ih =>
      intro hw ι S α F acc hacc
      refine ih (fun j hj => hw j (List.mem_cons_of_mem k hj)) (ι × Bool)
        (S ×ˢ (Finset.univ : Finset Bool))
        (fun p => α p.1 * hCoef (w k) (F p.1) p.2)
        (fun p => update (F p.1) (w k) p.2)
        (Com.useq acc (Com.embedU (FormalRV.Framework.BaseUCom.H (w k)))) ?_
      show c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H (w k))) (c_eval acc rho0) = _
      rw [hacc]
      exact superOf_H_step dim (w k) (hw k List.mem_cons_self) S α F

/-- ★★★★★ **A BAND ON A BASIS STATE.**  The starting point the program actually uses: the machine
    begins in a computational basis state, which is the one-branch `superOf`. -/
theorem foldl_H_of_pure (dim : Nat) (w : Nat → Nat) (f : Nat → Bool)
    (l : List Nat) (hw : ∀ k ∈ l, w k < dim) :
    ∃ (ι2 : Type) (S2 : Finset ι2) (α2 : ι2 → ℂ) (F2 : ι2 → (Nat → Bool)),
      c_eval (l.foldl (fun a k => Com.useq a
          (Com.embedU (FormalRV.Framework.BaseUCom.H (w k)))) Com.cskip) (pureOf dim f)
        = superOf dim S2 α2 F2 := by
  classical
  refine foldl_H_superOf dim w (pureOf dim f) l hw Unit ({()} : Finset Unit) (fun _ => 1)
    (fun _ => f) Com.cskip ?_
  show pureOf dim f = _
  rw [superOf_singleton]

/-- **★★★★★★ THE BAND, THEN THE FRAGMENT — THE WHOLE COMPOSITION.**

    A Hadamard band followed by ANY `dFrag` gadget, on a computational basis input, produces the
    `dSem`-relabelled superposition with pair weights `κ` and `κ h h = 1`.

    ⇒ This is `gApproxModexp`'s shape: an `H` mask, then the per-prime bodies.  The obligation §5b
    isolated is discharged by §5c, so nothing is assumed here. -/
theorem Hband_then_dFrag (dim : Nat) (hd : 0 < dim) (w : Nat → Nat) (l : List Nat)
    (hw : ∀ k ∈ l, w k < dim) (f : Nat → Bool)
    (c : Circ) (hfrag : dFrag c = true) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hs : dSafe dim off c env aenv) :
    ∃ (ι2 : Type) (S2 : Finset ι2) (α2 : ι2 → ℂ) (F2 : ι2 → (Nat → Bool))
      (C : BaseCom dim) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      c.toBaseCom aenv dim env off = some C
      ∧ (∀ h, κ h h = 1)
      ∧ c_eval (Com.useq (l.foldl (fun a k => Com.useq a
            (Com.embedU (FormalRV.Framework.BaseUCom.H (w k)))) Com.cskip) C) (pureOf dim f)
          = ∑ x ∈ S2, ∑ y ∈ S2, ((α2 x * star (α2 y)) * κ (F2 x) (F2 y))
              • outerOf dim (dSem aenv off c env (F2 x)) (dSem aenv off c env (F2 y)) := by
  obtain ⟨ι2, S2, α2, F2, hband⟩ := foldl_H_of_pure dim w f l hw
  obtain ⟨C, κ, hC, h1, hcomp⟩ :=
    prefix_then_dFrag dim hd _ c hfrag aenv env off hs S2 α2 F2 (pureOf dim f) hband
  exact ⟨ι2, S2, α2, F2, C, κ, hC, h1, hcomp⟩

/-! ## §5d. ★★★★★★ AT THE `Circ` LEVEL — THE SHIPPED SHAPE

§5c is about a `BaseCom` fold.  `gApproxModexp` is written as `forRange "b" 0 maskBits (H …) ⨾ …`,
so §5d states the same thing on that syntax, with `toBaseCom_forRange_foldl_mem` supplying the
lowering.  ⇒ Nothing about the composition is assumed; it is read off the frozen constructor. -/

/-- The lowering of a `forRange` whose body is a bare `H`, as the `useq`-fold §5c consumes.  By
    `toBaseCom_forRange_foldl_mem` with the cell chosen by `rfl`. -/
theorem forRange_H_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi q : GExpr) :
    (Circ.forRange v lo hi (Circ.H q)).toBaseCom aenv dim env off
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => Com.useq a (Com.embedU (FormalRV.Framework.BaseUCom.H
            (off + q.eval ((v, lo.eval env aenv + k) :: env) aenv)))) Com.cskip) :=
  toBaseCom_forRange_foldl_mem dim aenv env off v lo hi (Circ.H q)
    (fun k => Com.embedU (FormalRV.Framework.BaseUCom.H
      (off + q.eval ((v, lo.eval env aenv + k) :: env) aenv)))
    (fun _ _ => rfl)

/-- **★★★★★★ THE FROZEN SHAPE: `forRange (H …) ⨾ <dFrag gadget>`, ON A BASIS INPUT.**

    This is `gApproxModexp`'s opening composition, stated on the syntax rather than on a lowering:
    the Hadamard mask, then anything in the fragment.  The whole thing lowers, and its channel sends
    the machine's basis start state to the `dSem`-relabelled superposition with pair weights `κ`,
    `κ h h = 1`.

    ★ Every ingredient is reused: `forRange_H_toBaseCom` for the mask's lowering,
    `foldl_H_of_pure` for its closed form, `dFrag_pair_channel` for the gadget, and
    `prefix_then_dFrag` to join them.

    ⚠ The band's wire condition `hw` is a genuine hypothesis, not a convenience: an out-of-range
    Hadamard would make `uc_eval` degenerate, and the statement would say nothing. -/
theorem forRange_H_then_dFrag (dim : Nat) (hd : 0 < dim)
    (v : String) (lo hi q : GExpr) (c : Circ) (hfrag : dFrag c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hs : dSafe dim off c env aenv)
    (hw : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      off + q.eval ((v, lo.eval env aenv + k) :: env) aenv < dim)
    (f : Nat → Bool) :
    ∃ (ι2 : Type) (S2 : Finset ι2) (α2 : ι2 → ℂ) (F2 : ι2 → (Nat → Bool))
      (D : BaseCom dim) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      (Circ.seq (Circ.forRange v lo hi (Circ.H q)) c).toBaseCom aenv dim env off = some D
      ∧ (∀ h, κ h h = 1)
      ∧ c_eval D (pureOf dim f)
          = ∑ x ∈ S2, ∑ y ∈ S2, ((α2 x * star (α2 y)) * κ (F2 x) (F2 y))
              • outerOf dim (dSem aenv off c env (F2 x)) (dSem aenv off c env (F2 y)) := by
  classical
  obtain ⟨ι2, S2, α2, F2, C2, κ2, hC2, h12, hcomp2⟩ := Hband_then_dFrag dim hd
    (fun k => off + q.eval ((v, lo.eval env aenv + k) :: env) aenv)
    (List.range (hi.eval env aenv - lo.eval env aenv))
    (fun k hk => hw k (List.mem_range.mp hk)) f c hfrag aenv env off hs
  refine ⟨ι2, S2, α2, F2, Com.useq ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
      (fun a k => Com.useq a (Com.embedU (FormalRV.Framework.BaseUCom.H
        (off + q.eval ((v, lo.eval env aenv + k) :: env) aenv)))) Com.cskip) C2, κ2, ?_, h12, hcomp2⟩
  show (match (Circ.forRange v lo hi (Circ.H q)).toBaseCom aenv dim env off,
          c.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [forRange_H_toBaseCom dim aenv env off v lo hi q, hC2]

/-! ## §6. ★★ NON-VACUITY

The judgement refuses what it should refuse, and its coefficient is not free. -/

/-- ★★★ **AN UNEXPANDED `call` HAS NO PAIR CHANNEL** — lowerability is in the judgement, so a
    `PairChan` chain cannot smuggle one through. -/
theorem call_has_no_pair_channel (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (n : String) (args : List GExpr) :
    ¬ PairChan dim aenv env off (Circ.call n args MapExpr.idM) := by
  rintro ⟨C, hC, -⟩
  rw [show Circ.toBaseCom aenv dim (Circ.call n args MapExpr.idM) env off = none from rfl] at hC
  simp at hC

/-- ★★★ …and `.inv` likewise. -/
theorem inv_has_no_pair_channel (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (b : Circ) :
    ¬ PairChan dim aenv env off (Circ.inv b) := by
  rintro ⟨C, hC, -⟩
  rw [show Circ.toBaseCom aenv dim (Circ.inv b) env off = none from rfl] at hC
  simp at hC

/-- ★★★ **`κ f f = 1` IS NOT FREE.**  It is what §4 consumes; without it the pair statement would be
    compatible with a channel that scales the diagonal, i.e. would not imply the diagonal column. -/
theorem diagonal_coefficient_is_pinned (dim : Nat) (C : BaseCom dim)
    (π : (Nat → Bool) → (Nat → Bool)) (h : IsPair dim C π) (f : Nat → Bool) :
    c_eval C (pureOf dim f) = pureOf dim (π f) := by
  obtain ⟨κ, h1, hv⟩ := h
  rw [← outerOf_self, hv f f, h1 f, one_smul, outerOf_self]

/-! ## §7. Verifier gate -/

#verify_clean isPair_cskip
#verify_clean isPair_useq
#verify_clean isPair_foldl
#verify_clean pairChan_of_dRev
#verify_clean dFrag_pair_channel
#verify_clean pair_channel_diagonal_agrees
#verify_clean dFrag_superposition
#verify_clean prefix_then_dFrag
#verify_clean embedU_H_is_a_superposition
#verify_clean embedU_H_outer_sum
#verify_clean superOf_H_step
#verify_clean foldl_H_superOf
#verify_clean foldl_H_of_pure
#verify_clean Hband_then_dFrag
#verify_clean forRange_H_toBaseCom
#verify_clean forRange_H_then_dFrag
#verify_clean call_has_no_pair_channel
#verify_clean inv_has_no_pair_channel
#verify_clean diagonal_coefficient_is_pinned

end FormalRV.Shor.ProgramAdapters.CircPairFragment
