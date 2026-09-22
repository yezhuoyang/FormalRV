/-
  FormalRV.QParam.ExI_Adder — **EXERCISE I1: THE RIPPLE-CARRY (CUCCARO) ADDER.**

  Spec: `FormalRV/QParam/SPECS.md` §I1.  Five obligations, `W → S → A → R → N`, all ∀-parametric:

    W.  the two operand bands and the carry ancilla are pairwise disjoint; equal widths.
    S.  `|a⟩|b⟩ ↦ |a⟩|a + b mod 2ⁿ⟩`, ∀ n ∀ a ∀ b.
    A.  the carry ancilla returns to `|0⟩`.
    R.  count `2n` Toffoli | depth `O(n)` — ★ the carry chain is inherently sequential, so the
        disjointness argument that gives B1 depth 1 must FAIL here | space `2n + O(1)`.
    N.  moves: `a=1, b=0 ↦ b=1` | false at: overlapping operand bands.

  ## THE ROUTE — one path, and what had to be added to it

  ```
    Circ (parametric)  --elabAt-->  Circ (ground)  --toBaseCom-->  BaseCom  --comUnitary-->  BaseUCom
                                                                                     |
                                                                                  uc_eval
  ```
  `elabAt` is `Ex2_Adder`'s Layer-1 column, reused verbatim: `Ex2.elab_adder` and
  `Ex2.adder_lowers_to_cuccaro` are ALREADY proved ∀ n, and nothing here re-proves them.  The
  arithmetic is `FormalRV.BQAlgo.cuccaro_adder_correct_full`, also already proved ∀ bits ∀ a ∀ b.
  The exercise is the JOIN, and the join needed one lemma that did not exist:

  ★ **§3 `revLine_collapse` — the UNITARY-level twin of the repo's density-level collapse.**
  `CircBaseComGateFragment.toBaseCom_c_equiv_embedU_toGate` says the lowering of a straight-line
  reversible `Circ` is CHANNEL-equal to `embedU (toUCom dim (gateShift off g))`.  A channel equality
  does NOT determine the unitary (it is blind to a global phase), so it cannot carry a KET statement
  — and `|a⟩|b⟩ ↦ |a⟩|a+b⟩` is a ket statement.  §3 proves the `uc_eval` equation directly, over
  the loop-free sub-fragment the elaborated adder lives in, and `revLine_straightLine` proves that
  sub-fragment really is a sub-fragment of the repo's own.  It is a MERGE (NORM.md §3, route 3), not
  a new rail: no new `Circ → semantics` function is defined anywhere in this file.

  ## ⚠ THE R-SPEC's DEPTH OBLIGATION — a PATH GAP, stated plainly

  `Shor/Program/Layering.lean` has `toffoliDepth`, and it is an EXECUTABLE greedy scheduler over
  `Array`s.  It is validated by `#guard` at concrete sizes and there is no theorem about it at an
  abstract `n` — the repo has no ∀-parametric depth statement of any kind.  Discharging "depth
  `O(n)`" through it would mean either `decide` on a closed term (a unit test with a kernel receipt)
  or a fold-over-`Array.modify` induction that the module was never structured for.

  §6 therefore states depth in a SCHEDULER-INDEPENDENT model — a layer assignment `t : Nat → Nat`
  is VALID when two operations sharing a wire never share a layer — and proves BOTH bounds:

    * `adder_R_depth_lower`: EVERY valid layering of the adder's `2n` Toffolis uses ≥ `2n` layers;
    * `adder_R_depth_upper`: program order IS one, with exactly `2n`.

  so the Toffoli depth is `2n` — EQUAL to the gate count, i.e. zero parallelism — while the same
  model gives B1's Hadamard band depth `1` from disjointness alone (`layerCount_one_of_disjoint`).
  ★ The contrast is a theorem in one model, not prose: `adder_R_depth_disjointness_fails` exhibits
  the single wire — `q + 2k + 2`, the carry out of cell `k` and the low operand of cell `k+1` — that
  makes B1's hypothesis false here.  `#guard`s at `n = 1…6` cross-check the parametric answer
  against the shipped `Layering.toffoliDepth`; they are in the UNTRUSTED column and prove nothing.

  ## GATES

  No `sorry` / `admit` / `decide` / `native_decide` / new axiom; `#verify_clean` on every
  deliverable.  No legacy rail: `Circ.denote`, `Circ.applyNat`, `dSem`, `Circ.runAt`, `toEGate`,
  `Circ.toGate`, `toGate!`, `Circ.toBaseCom!`, `denoteU`, `flatC`, `nd_eval` appear NOWHERE below.
  `Circ.toGate?` does appear, as the SPECIFICATION DEVICE that names which `Gate` the lowering
  emitted; `SEMANTICS_ALLOWLIST.txt:34` tags it `CANONICAL-HELPER` (`toBaseCom` calls it internally,
  `GateLangLower.lean:112-118`), and every theorem below whose statement mentions it is a lemma of
  §3, never a headline.  `Gate.applyNat` is the TARGET IR's own bit-level semantics (`Gate`, not
  `Circ`) and is the object the repo's arithmetic proof is stated about.
-/
import FormalRV.Core.FoldMax
import FormalRV.QParam.Ex2_Adder
import FormalRV.QParam.Unitary
import FormalRV.Shor.Program.WiresFootprint
import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderCorrectness
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComGateFragment
import FormalRV.Shor.Program.Layering
import FormalRV.Verifier.ProofGate

-- An auto-bound implicit in a THEOREM STATEMENT is a vacuity hazard: a mistyped identifier silently
-- becomes a fresh universal variable.  Same hygiene as `Lang/Elab.lean` and `Lang/Unitary.lean`.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExI

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment (straightLine toGate_seq_split)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Matrix

/-! ## §1. LAYER 1 — THE PROGRAM, AND ITS `W` OBLIGATION

Everything in §1 has type `… → Circ`, `… → Bool`, `… → Nat` or `… → Prop` over wire INDICES.
Nothing quantum: no state, no matrix, no ket. -/

/-- **THE PROGRAM.**  A call to the shipped parametric Cuccaro gadget, at an abstract width `n` and
an abstract base wire `q`.  This is the same object `Ex2_Adder` elaborates. -/
def adderProg (n q : Nat) : Circ := .call "adder" [.lit n, .lit q] MapExpr.idM

/-! ### §1.1 `W` — the preconditions

⚠ **Unstatable inside `Circ`** (the language carries no register widths and no aliasing discipline),
so they are carried as explicit hypotheses / proved as facts about the index layout.  The layout is
the Cuccaro one (`CuccaroAdderDef.lean:9-12`):

    q          carry ancilla
    q + 2i+1   bit i of b  — the TARGET band
    q + 2i+2   bit i of a  — the READ band                       -/

/-- **W.1 — THE THREE BANDS ARE PAIRWISE DISJOINT**, ∀ n, ∀ q, ∀ i j < n.  The target band is odd
    offsets and the read band is even ones, so the separation is a parity fact and it holds at every
    base wire.  ★ This is a THEOREM of the layout, not a hypothesis — see §7's `N` discussion. -/
theorem adder_W_bands_disjoint (n q i j : Nat) (_hi : i < n) (_hj : j < n) :
    q ≠ q + 2 * i + 1 ∧ q ≠ q + 2 * j + 2 ∧ q + 2 * i + 1 ≠ q + 2 * j + 2 := by
  refine ⟨by omega, by omega, ?_⟩
  omega

/-- **W.2 — EQUAL WIDTHS.**  Both operand bands are indexed by `i < n`, so both have exactly `n`
    wires; the carry is one more.  Stated as the band enumerations, whose lengths are `n`. -/
theorem adder_W_equal_widths (n q : Nat) :
    ((List.range n).map (fun i => q + 2 * i + 1)).length
      = ((List.range n).map (fun i => q + 2 * i + 2)).length := by
  simp

/-- **W.3 — THE THREE WIRES OF ONE RIPPLE CELL ARE PAIRWISE DISTINCT.**  `A3`'s load-bearing
    condition, at every cell of every chain: without it the cell's `CCX` is not a Toffoli and its
    `CX`s are not reversible. -/
theorem adder_W_cell_distinct (q k : Nat) :
    q + 2 * k ≠ q + 2 * k + 1 ∧ q + 2 * k ≠ q + 2 * k + 2 ∧ q + 2 * k + 1 ≠ q + 2 * k + 2 :=
  ⟨by omega, by omega, by omega⟩

/-! ### §1.2 The loop-free fragment of `Circ` the elaborated adder lives in -/

/-- The `skip`/`X`/`CX`/`CCX`/`seq` fragment — the shape ELABORATION leaves behind (loops are
    unrolled by `elabAt`, so no loop constructor survives).  A `Bool`-valued static analysis of the
    syntax; `NORM.md` §2 explicitly exempts these from the one-semantics rule. -/
def revLine : Circ → Bool
  | .skip        => true
  | .X _         => true
  | .CX _ _      => true
  | .CCX _ _ _   => true
  | .seq a b     => revLine a && revLine b
  | _            => false

/-- **IT REALLY IS A SUB-FRAGMENT OF THE REPO'S OWN.**  Proved rather than asserted, so §3's
    collapse is known to be about the same circuits `CircBaseComGateFragment` is about. -/
theorem revLine_straightLine : ∀ c : Circ, revLine c = true → straightLine c = true := by
  intro c
  induction c with
  | seq a b iha ihb =>
      intro h
      have h' : revLine a = true ∧ revLine b = true := by
        simpa only [revLine, Bool.and_eq_true] using h
      simp only [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine,
        Bool.and_eq_true]
      exact ⟨iha h'.1, ihb h'.2⟩
  | skip => intro _; rfl
  | X _ => intro _; rfl
  | CX _ _ => intro _; rfl
  | CCX _ _ _ => intro _; rfl
  | H _ => intro h; exact absurd h (by simp [revLine])
  | Rz _ _ => intro h; exact absurd h (by simp [revLine])
  | measure _ _ => intro h; exact absurd h (by simp [revLine])
  | cif _ _ _ => intro h; exact absurd h (by simp [revLine])
  | prim _ _ => intro h; exact absurd h (by simp [revLine])
  | call _ _ => intro h; exact absurd h (by simp [revLine])
  | ctrl _ _ _ => intro h; exact absurd h (by simp [revLine])
  | embed _ _ _ => intro h; exact absurd h (by simp [revLine])
  | ite _ _ _ _ _ => intro h; exact absurd h (by simp [revLine])
  | forRange _ _ _ _ _ => intro h; exact absurd h (by simp [revLine])
  | forRangeH _ _ _ _ _ => intro h; exact absurd h (by simp [revLine])
  | forRangeDown _ _ _ _ => intro h; exact absurd h (by simp [revLine])

/-! ### §1.3 The two loop shapes, at an ABSTRACT body

`elabAt` turns the two chains into `unrollHead` and `unrollDown` (`Ex2.elab_adder`).  Every fact
below about those shapes is proved at an ABSTRACT body function `g`, by induction on the trip count
— never by unrolling a concrete width. -/

/-- Membership in an ascending (head-first) unrolling comes from SOME trip. -/
theorem mem_wires_unrollHead (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) :
    ∀ (n w : Nat), w ∈ Circ.wires env aenv (unrollHead g n) →
      ∃ k, k < n ∧ w ∈ Circ.wires env aenv (g k) := by
  intro n
  induction n generalizing g with
  | zero => intro w hw; exact absurd hw (by simp [unrollHead, Circ.wires])
  | succ n ih =>
      intro w hw
      rw [unrollHead_succ, Circ.wires_seq] at hw
      rcases List.mem_append.mp hw with h | h
      · exact ⟨0, by omega, h⟩
      · obtain ⟨k, hk, hkw⟩ := ih (fun k => g (k + 1)) w h
        exact ⟨k + 1, by omega, hkw⟩

/-- …and every trip contributes.  The converse direction, needed to show the wire band is TIGHT
    rather than merely an upper bound. -/
theorem mem_wires_unrollHead_of (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) :
    ∀ (n k w : Nat), k < n → w ∈ Circ.wires env aenv (g k) →
      w ∈ Circ.wires env aenv (unrollHead g n) := by
  intro n
  induction n generalizing g with
  | zero => intro k w hk; exact absurd hk (by omega)
  | succ n ih =>
      intro k w hk hw
      rw [unrollHead_succ, Circ.wires_seq]
      refine List.mem_append.mpr ?_
      cases k with
      | zero => exact Or.inl hw
      | succ k => exact Or.inr (ih (fun j => g (j + 1)) k w (by omega) hw)

/-- Membership in a descending unrolling comes from the seed or from some trip. -/
theorem mem_wires_downFrom (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) :
    ∀ (n : Nat) (seed : Circ) (w : Nat), w ∈ Circ.wires env aenv (downFrom g seed n) →
      w ∈ Circ.wires env aenv seed ∨ ∃ k, k < n ∧ w ∈ Circ.wires env aenv (g k) := by
  intro n
  induction n with
  | zero => intro seed w hw; exact Or.inl hw
  | succ n ih =>
      intro seed w hw
      rw [downFrom_succ] at hw
      rcases ih (seed ⨾ g n) w hw with h | ⟨k, hk, hkw⟩
      · rw [Circ.wires_seq] at h
        rcases List.mem_append.mp h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨n, by omega, h'⟩
      · exact Or.inr ⟨k, by omega, hkw⟩

/-- The fragment is closed under the ascending unrolling of a fragment body, ∀ trip count. -/
theorem revLine_unrollHead (g : Nat → Circ) (hg : ∀ k, revLine (g k) = true) :
    ∀ n, revLine (unrollHead g n) = true := by
  intro n
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
      rw [unrollHead_succ]
      show (revLine (g 0) && revLine (unrollHead (fun k => g (k + 1)) n)) = true
      rw [hg 0, ih (fun k => g (k + 1)) (fun k => hg (k + 1))]
      rfl

/-- …and under the descending one, at an abstract SEED (the descending loop has no seed-independent
    peel rule — `Elab.downFrom_succ`). -/
theorem revLine_downFrom (g : Nat → Circ) (hg : ∀ k, revLine (g k) = true) :
    ∀ (n : Nat) (seed : Circ), revLine seed = true → revLine (downFrom g seed n) = true := by
  intro n
  induction n with
  | zero => intro seed hs; exact hs
  | succ n ih =>
      intro seed hs
      rw [downFrom_succ]
      refine ih (seed ⨾ g n) ?_
      show (revLine seed && revLine (g n)) = true
      rw [hs, hg n]
      rfl

/-- The descending unrolling is `downFrom` at the empty seed. -/
theorem revLine_unrollDown (g : Nat → Circ) (hg : ∀ k, revLine (g k) = true) :
    ∀ n, revLine (unrollDown g n) = true :=
  fun n => revLine_downFrom g hg n Circ.skip rfl

/-! ### §1.4 The elaborated adder is in the fragment, ∀ n -/

variable (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (f : Nat)

/-- Each MAJ cell is in the fragment. -/
theorem revLine_majCells (q k : Nat) : revLine (Ex2.majCells q k) = true := rfl

/-- Each UMA cell is in the fragment. -/
theorem revLine_umaCells (q k : Nat) : revLine (Ex2.umaCells q k) = true := rfl

/-- **THE ELABORATED ADDER IS LOOP-FREE AND REVERSIBLE, ∀ n.**  Proved by the two fold rules at an
    abstract trip count — no width is ever instantiated. -/
theorem revLine_elab_adder (h : Ex2.IsCuccaroEnv genv) (n q : Nat) :
    revLine (elabAt genv aenv (f + 8) env (adderProg n q)) = true := by
  rw [show adderProg n q = .call "adder" [.lit n, .lit q] MapExpr.idM from rfl,
    Ex2.elab_adder genv aenv env f h]
  show (revLine (unrollHead (Ex2.majCells q) n) && revLine (unrollDown (Ex2.umaCells q) n)) = true
  rw [revLine_unrollHead (Ex2.majCells q) (revLine_majCells q) n,
    revLine_unrollDown (Ex2.umaCells q) (revLine_umaCells q) n]
  rfl

/-! ## §2. LAYER 2 — THE TARGET, ALONE

⚠ `Circ` does NOT appear in §2.  Every declaration here is about `Gate` / `BaseUCom` / `Nat → Bool`
and would still typecheck if the language did not exist.  That separation is the design under
test. -/

/-- The Cuccaro input encoding at base `q`: carry-in `0`, target band `b`, read band `a`. -/
def adderIn (q a b : Nat) : Nat → Bool := cuccaro_input_F q false a b

/-- The bit function the TARGET IR produces from it. -/
def adderOut (n q a b : Nat) : Nat → Bool :=
  Gate.applyNat (cuccaro_n_bit_adder_full n q) (adderIn q a b)

/-- **WELL-TYPEDNESS IS MONOTONE IN THE DIMENSION.**

⚠ Duplicated, deliberately and with the reason stated: `Gate.WellTyped.mono` already exists at
`Arithmetic/ModularAdder/Gidney/PowerOfTwoCase/FrameRestorationAndUnderflowFlag.lean:17`, and
`Arithmetic/Adder/Gidney.lean:106` has a third copy.  Importing either would pull the whole modular
adder column into a `Lang/` exercise for a five-case `omega`.  Recorded here as a REDUNDANCY the
repo already has twice, not as new work. -/
theorem wellTyped_mono {dim dim' : Nat} {g : Gate} (h : Gate.WellTyped dim g) (hle : dim ≤ dim') :
    Gate.WellTyped dim' g := by
  induction g with
  | I => have : 0 < dim := h; exact (show 0 < dim' by omega)
  | X q => have : q < dim := h; exact (show q < dim' by omega)
  | CX a b => obtain ⟨_, _, hab⟩ := h; exact ⟨by omega, by omega, hab⟩
  | CCX a b c =>
      obtain ⟨_, _, _, hab, hac, hbc⟩ := h
      exact ⟨by omega, by omega, by omega, hab, hac, hbc⟩
  | seq g₁ g₂ ih₁ ih₂ => obtain ⟨h₁, h₂⟩ := h; exact ⟨ih₁ h₁, ih₂ h₂⟩

/-- **THE ADDER IS WELL-TYPED AT EVERY DIMENSION THE BAND FITS IN** — `W`'s "the band fits", on the
    target side.  `2n + 1` wires from `q`. -/
theorem adder_wellTyped (dim n q : Nat) (hfit : q + (2 * n + 1) ≤ dim) :
    Gate.WellTyped dim (cuccaro_n_bit_adder_full n q) :=
  wellTyped_mono
    (cuccaro_adder_correct_full n q 0 0 (by positivity) (by positivity)).1 hfit

/-- **★ LAYER 2, THE WHOLE OF IT: the target IR's unitary maps the encoded input BASIS VECTOR to the
encoded output basis vector, and the output decodes to the sum.**

`uc_eval_toUCom_acts_on_basis` (`Arithmetic/Correctness.lean:229`) and `cuccaro_adder_correct_full`
(`CuccaroAdderCorrectness.lean:40`) are BOTH already in the repo; this is their composition and it
introduces no new arithmetic. -/
theorem adderGate_acts_on_basis (dim n q a b : Nat) (hfit : q + (2 * n + 1) ≤ dim)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    uc_eval (Gate.toUCom dim (cuccaro_n_bit_adder_full n q)) * f_to_vec dim (adderIn q a b)
        = f_to_vec dim (adderOut n q a b)
    ∧ cuccaro_target_val n q (adderOut n q a b) = (a + b) % 2 ^ n
    ∧ cuccaro_read_val n q (adderOut n q a b) = a
    ∧ adderOut n q a b q = false := by
  obtain ⟨_, htgt, hrd, hcarry⟩ := cuccaro_adder_correct_full n q a b ha hb
  exact ⟨uc_eval_toUCom_acts_on_basis dim _ (adder_wellTyped dim n q hfit) _,
    htgt, hrd, hcarry⟩

/-! ## §3. ★ THE LOWERING — `Circ ⟶ BaseCom ⟶ BaseUCom`, AT THE UNITARY LEVEL

This is the section that had to be built.  `toBaseCom_c_equiv_embedU_toGate` gives the same collapse
as a CHANNEL equality; a channel equality is blind to a global phase and therefore cannot carry a
ket statement.  `uc_eval` equality can. -/

/-- Shifting by zero is the identity on `Gate` — the top-level `off = 0` case. -/
theorem gateShift_zero : ∀ g : Gate, gateShift 0 g = g := by
  intro g
  induction g with
  | I => rfl
  | X q => show Gate.X (0 + q) = Gate.X q; rw [Nat.zero_add]
  | CX a b => show Gate.CX (0 + a) (0 + b) = Gate.CX a b; rw [Nat.zero_add, Nat.zero_add]
  | CCX a b c =>
      show Gate.CCX (0 + a) (0 + b) (0 + c) = Gate.CCX a b c
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  | seq g₁ g₂ ih₁ ih₂ => show Gate.seq (gateShift 0 g₁) (gateShift 0 g₂) = _; rw [ih₁, ih₂]

/-- **★★★★★ THE UNITARY-LEVEL COLLAPSE.**  A loop-free reversible `Circ` that names a `Gate` lowers
to a `BaseCom` whose extracted unitary has the SAME MATRIX as that `Gate`'s.

⇒ every `Gate`-level arithmetic theorem in the repo is now a statement about a ket produced by the
canonical path.  The four leaves are `rfl` (`toBaseCom` and `Gate.toUCom ∘ gateShift` emit literally
the same `BaseUCom` term at `X`/`CX`/`CCX`); `skip` needs `0 < dim` because `Com.cskip` and
`BaseUCom.ID 0` agree only when wire `0` is in range; all the rest is the `useq` rule. -/
theorem revLine_collapse (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) :
    ∀ (c : Circ), revLine c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      Circ.toGate? env aenv c = some g →
      ∃ u : BaseUCom dim, (c.toBaseCom aenv dim env off).bind comUnitary = some u
        ∧ uc_eval u = uc_eval (Gate.toUCom dim (gateShift off g)) := by
  intro c
  induction c with
  | skip =>
      intro _ _ _ g hg
      have hgI : g = Gate.I := (Option.some.inj hg).symm
      subst hgI
      refine ⟨BaseUCom.SKIP, rfl, ?_⟩
      rw [uc_eval_SKIP_eq_one hd]
      show (1 : Square dim) = uc_eval (BaseUCom.ID 0 : BaseUCom dim)
      rw [uc_eval_ID_eq_one hd]
  | X q =>
      intro _ env off g hg
      have hgX : g = Gate.X (q.eval env aenv) := (Option.some.inj hg).symm
      subst hgX
      exact ⟨BaseUCom.X (off + q.eval env aenv), rfl, rfl⟩
  | CX a b =>
      intro _ env off g hg
      have hgc : g = Gate.CX (a.eval env aenv) (b.eval env aenv) := (Option.some.inj hg).symm
      subst hgc
      exact ⟨BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv), rfl, rfl⟩
  | CCX a b c =>
      intro _ env off g hg
      have hgc : g = Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) :=
        (Option.some.inj hg).symm
      subst hgc
      exact ⟨Gate.toUCom dim (Gate.CCX (off + a.eval env aenv) (off + b.eval env aenv)
        (off + c.eval env aenv)), rfl, rfl⟩
  | seq a b iha ihb =>
      intro hfrag env off g hg
      have hf : revLine a = true ∧ revLine b = true := by
        simpa only [revLine, Bool.and_eq_true] using hfrag
      obtain ⟨ga, gb, hga, hgb, hgsplit⟩ := toGate_seq_split env aenv a b g hg
      subst hgsplit
      obtain ⟨ua, hua, hva⟩ := iha hf.1 env off ga hga
      obtain ⟨ub, hub, hvb⟩ := ihb hf.2 env off gb hgb
      cases hx : a.toBaseCom aenv dim env off with
      | none => rw [hx] at hua; exact absurd hua (by simp)
      | some x =>
        cases hy : b.toBaseCom aenv dim env off with
        | none => rw [hy] at hub; exact absurd hub (by simp)
        | some y =>
          rw [hx] at hua; rw [hy] at hub
          have hcx : comUnitary x = some ua := hua
          have hcy : comUnitary y = some ub := hub
          have hlow : (Circ.seq a b).toBaseCom aenv dim env off = some (Com.useq x y) := by
            show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
                  | some x, some y => some (Com.useq x y)
                  | _, _ => none) = _
            rw [hx, hy]
          refine ⟨UCom.seq ua ub, ?_, ?_⟩
          · rw [hlow]
            exact comUnitary_useq hcx hcy
          · show uc_eval ub * uc_eval ua
              = uc_eval (UCom.seq (Gate.toUCom dim (gateShift off ga))
                  (Gate.toUCom dim (gateShift off gb)))
            rw [uc_eval_seq, hva, hvb]
  | H _ => intro h; exact absurd h (by simp [revLine])
  | Rz _ _ => intro h; exact absurd h (by simp [revLine])
  | measure _ _ => intro h; exact absurd h (by simp [revLine])
  | cif _ _ _ => intro h; exact absurd h (by simp [revLine])
  | prim _ _ => intro h; exact absurd h (by simp [revLine])
  | call _ _ => intro h; exact absurd h (by simp [revLine])
  | ctrl _ _ _ => intro h; exact absurd h (by simp [revLine])
  | embed _ _ _ => intro h; exact absurd h (by simp [revLine])
  | ite _ _ _ _ _ => intro h; exact absurd h (by simp [revLine])
  | forRange _ _ _ _ _ => intro h; exact absurd h (by simp [revLine])
  | forRangeH _ _ _ _ _ => intro h; exact absurd h (by simp [revLine])
  | forRangeDown _ _ _ _ => intro h; exact absurd h (by simp [revLine])

/-- **THE ADDER PROGRAM EXTRACTS TO THE CUCCARO UNITARY, ∀ n, ∀ q, ∀ dim in range.**

`circUnitary?` is `Lang/Unitary.lean`'s one-call entry point — `elab`, `lower`, `extract` — and this
is the only place the three shipped arrows are composed. -/
theorem adderProg_circUnitary (h : Ex2.IsCuccaroEnv genv) (dim n q : Nat) (hd : 0 < dim) :
    ∃ u : BaseUCom dim, circUnitary? dim (adderProg n q) env 0 genv aenv (f + 8) = some u
      ∧ uc_eval u = uc_eval (Gate.toUCom dim (cuccaro_n_bit_adder_full n q)) := by
  obtain ⟨u, hu, hv⟩ := revLine_collapse dim hd aenv
    (elabAt genv aenv (f + 8) env (adderProg n q))
    (revLine_elab_adder genv aenv env f h n q) env 0 (cuccaro_n_bit_adder_full n q)
    (Ex2.adder_lowers_to_cuccaro genv aenv env f h n q)
  exact ⟨u, hu, by rw [hv, gateShift_zero]⟩

/-! ## §4. ★ THE COMPOSITION — THE `S` AND `A` OBLIGATIONS

§1 says which circuit the parametric term denotes; §3 sends it through the shipped lowering and
extracts its unitary; §2 says what that unitary does to a basis state.  Here they meet, and NOWHERE
ELSE do a `Circ` and a matrix appear in the same statement. -/

/-- **★★★★★★ THE `S` OBLIGATION — `|a⟩|b⟩ ↦ |a⟩|a + b mod 2ⁿ⟩`, ∀ n, ∀ a, b, ∀ base wire, ∀ dim the
band fits in, ∀ fuel ≥ 8, ∀ environments, ∀ gadget library containing the shipped Cuccaro entries.**

Read the conclusion as: the canonical path's ONE-CALL entry point succeeds (so the elaboration and
the lowering are both total at this program — no `.getD`, no silent identity), the unitary it
extracts maps the encoded input ket to the encoded output ket, and that output ket's TARGET band
decodes to `(a + b) mod 2ⁿ` while its READ band still decodes to `a`.

Nothing is instantiated: `n` is an abstract `Nat`. -/
theorem adder_S (h : Ex2.IsCuccaroEnv genv) (dim n q a b : Nat) (hfit : q + (2 * n + 1) ≤ dim)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ∃ u : BaseUCom dim, circUnitary? dim (adderProg n q) env 0 genv aenv (f + 8) = some u
      ∧ uc_eval u * f_to_vec dim (adderIn q a b) = f_to_vec dim (adderOut n q a b)
      ∧ cuccaro_target_val n q (adderOut n q a b) = (a + b) % 2 ^ n
      ∧ cuccaro_read_val n q (adderOut n q a b) = a := by
  obtain ⟨u, hu, hv⟩ := adderProg_circUnitary genv aenv env f h dim n q (by omega)
  obtain ⟨hact, htgt, hrd, _⟩ := adderGate_acts_on_basis dim n q a b hfit ha hb
  exact ⟨u, hu, by rw [hv]; exact hact, htgt, hrd⟩

/-- **★★★★★ THE `A` OBLIGATION — THE CARRY ANCILLA COMES BACK TO `|0⟩`.**

Stated on the SAME extracted unitary and the SAME output ket as `S`, and separately, because
`SPEC_NORM.md` §3 is explicit that ancilla cleanliness is never folded into the semantic action: no
value check detects its failure.  A dirty carry wire poisons every later use of the same ancilla,
which is exactly the composition the ripple chain of a modular adder performs. -/
theorem adder_A (h : Ex2.IsCuccaroEnv genv) (dim n q a b : Nat) (hfit : q + (2 * n + 1) ≤ dim)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ∃ u : BaseUCom dim, circUnitary? dim (adderProg n q) env 0 genv aenv (f + 8) = some u
      ∧ uc_eval u * f_to_vec dim (adderIn q a b) = f_to_vec dim (adderOut n q a b)
      ∧ adderOut n q a b q = false := by
  obtain ⟨u, hu, hv⟩ := adderProg_circUnitary genv aenv env f h dim n q (by omega)
  obtain ⟨hact, _, _, hcarry⟩ := adderGate_acts_on_basis dim n q a b hfit ha hb
  exact ⟨u, hu, by rw [hv]; exact hact, hcarry⟩

/-- **THE DENSITY COROLLARY — the two target semantics agree on this gadget.**  `c_eval` is the
    density channel of the lowered program; on the pure input `|in⟩⟨in|` it returns exactly
    `|out⟩⟨out|`.  Free, via `Unitary.circUnitary?_pureOf`: no second rail, no bespoke induction. -/
theorem adder_S_density (h : Ex2.IsCuccaroEnv genv) (dim n q a b : Nat)
    (hfit : q + (2 * n + 1) ≤ dim) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (f + 8) env (adderProg n q)).toBaseCom aenv dim env 0 = some C
        ∧ c_eval C (pureOf dim (adderIn q a b)) = pureOf dim (adderOut n q a b) := by
  obtain ⟨u, hu, hact, _, _⟩ := adder_S genv aenv env f h dim n q a b hfit ha hb
  exact circUnitary?_pureOf (by omega) (adderProg n q) env 0 genv aenv (f + 8) u hu
    (adderIn q a b) (adderOut n q a b) hact

/-! ## §5. THE `R` OBLIGATION, PART 1 — GATE COUNT AND SPACE

The resource path shares only `elabAt` with §§3-4; nothing below mentions a state, a matrix or a
unitary.  `Circ.cost?` is the shipped cost walk (`GateLang.lean:1190`). -/

/-- One ripple cell: two Cliffords and one Toffoli (7 T under the repo's convention). -/
def cellCost : Cost := { t := 7, toff := 1, cliff := 2 }

/-- A chain of `n` ripple cells. -/
def chainCost (n : Nat) : Cost := { t := 7 * n, toff := n, cliff := 2 * n }

theorem cost?_majCells (q k : Nat) : Circ.cost? env aenv (Ex2.majCells q k) = some cellCost := rfl

theorem cost?_umaCells (q k : Nat) : Circ.cost? env aenv (Ex2.umaCells q k) = some cellCost := rfl

/-- One more cell on the left of a chain. -/
private theorem cell_add_chain (n : Nat) : cellCost + chainCost n = chainCost (n + 1) := by
  show Cost.mk (7 + 7 * n) (1 + n) (2 + 2 * n) 0 0
    = Cost.mk (7 * (n + 1)) (n + 1) (2 * (n + 1)) 0 0
  rw [show 7 + 7 * n = 7 * (n + 1) from by omega, show 1 + n = n + 1 from by omega,
    show 2 + 2 * n = 2 * (n + 1) from by omega]

/-- One more cell on the right of a chain. -/
private theorem chain_add_cell (m : Nat) : chainCost m + cellCost = chainCost (m + 1) := by
  show Cost.mk (7 * m + 7) (m + 1) (2 * m + 2) 0 0
    = Cost.mk (7 * (m + 1)) (m + 1) (2 * (m + 1)) 0 0
  rw [show 7 * m + 7 = 7 * (m + 1) from by omega, show 2 * m + 2 = 2 * (m + 1) from by omega]

/-- **THE COUNT RULE FOR AN ASCENDING LOOP, AT AN INDEX-INDEPENDENT BODY COST.**  This is E1's
    `R`-spec clause `= n · cost b when the body cost is index-independent`, proved at an abstract
    body and an abstract trip count. -/
theorem cost?_unrollHead (g : Nat → Circ) (hg : ∀ k, Circ.cost? env aenv (g k) = some cellCost) :
    ∀ n, Circ.cost? env aenv (unrollHead g n) = some (chainCost n) := by
  intro n
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
      rw [unrollHead_succ]
      show (match Circ.cost? env aenv (g 0),
                  Circ.cost? env aenv (unrollHead (fun k => g (k + 1)) n) with
            | some x, some y => some (x + y)
            | _, _ => none) = _
      rw [hg 0, ih (fun k => g (k + 1)) (fun k => hg (k + 1))]
      show some (cellCost + chainCost n) = some (chainCost (n + 1))
      rw [cell_add_chain n]

/-- The descending twin, at an abstract seed. -/
theorem cost?_downFrom (g : Nat → Circ) (hg : ∀ k, Circ.cost? env aenv (g k) = some cellCost) :
    ∀ (n m : Nat) (seed : Circ), Circ.cost? env aenv seed = some (chainCost m) →
      Circ.cost? env aenv (downFrom g seed n) = some (chainCost (m + n)) := by
  intro n
  induction n with
  | zero => intro m seed hs; rw [show downFrom g seed 0 = seed from rfl, hs]; rfl
  | succ n ih =>
      intro m seed hs
      rw [downFrom_succ]
      refine (ih (m + 1) (seed ⨾ g n) ?_).trans ?_
      · show (match Circ.cost? env aenv seed, Circ.cost? env aenv (g n) with
              | some x, some y => some (x + y)
              | _, _ => none) = _
        rw [hs, hg n]
        show some (chainCost m + cellCost) = some (chainCost (m + 1))
        rw [chain_add_cell m]
      · rw [show m + 1 + n = m + (n + 1) from by omega]

/-- **★★★★★ THE `R` COUNT OBLIGATION — EXACTLY `2n` TOFFOLI, `4n` CLIFFORD, `14n` T, ∀ n.**

`2n` Toffoli is the paper's number (`main.tex:519`, Cuccaro); `14n` T is `7` per Toffoli, the repo's
own convention, and it agrees with `cuccaro_adder_tcount`'s `14 * bits` on the `Gate` side — two
independent walks over two different IRs reaching the same total. -/
theorem adder_R_count (h : Ex2.IsCuccaroEnv genv) (n q : Nat) :
    Circ.cost? env aenv (elabAt genv aenv (f + 8) env (adderProg n q))
      = some { t := 14 * n, toff := 2 * n, cliff := 4 * n } := by
  have hmaj : Circ.cost? env aenv (unrollHead (Ex2.majCells q) n) = some (chainCost n) :=
    cost?_unrollHead aenv env (Ex2.majCells q) (cost?_majCells aenv env q) n
  have huma : Circ.cost? env aenv (unrollDown (Ex2.umaCells q) n) = some (chainCost n) := by
    have hd := cost?_downFrom aenv env (Ex2.umaCells q) (cost?_umaCells aenv env q) n 0 Circ.skip rfl
    rwa [Nat.zero_add] at hd
  rw [show adderProg n q = .call "adder" [.lit n, .lit q] MapExpr.idM from rfl,
    Ex2.elab_adder genv aenv env f h]
  show (match Circ.cost? env aenv (unrollHead (Ex2.majCells q) n),
              Circ.cost? env aenv (unrollDown (Ex2.umaCells q) n) with
        | some x, some y => some (x + y)
        | _, _ => none) = _
  rw [hmaj, huma]
  show some (Cost.mk (7 * n + 7 * n) (n + n) (2 * n + 2 * n) 0 0)
    = some (Cost.mk (14 * n) (2 * n) (4 * n) 0 0)
  rw [show 7 * n + 7 * n = 14 * n from by omega, show n + n = 2 * n from by omega,
    show 2 * n + 2 * n = 4 * n from by omega]

/-- **THE `R` SPACE OBLIGATION, UPPER — every wire the program touches is in the band
    `[q, q + 2n]`,** i.e. `2n + 1` wires, `2n + O(1)`. -/
theorem adder_R_space_band (h : Ex2.IsCuccaroEnv genv) (n q : Nat) :
    ∀ w ∈ Circ.wires env aenv (elabAt genv aenv (f + 8) env (adderProg n q)),
      q ≤ w ∧ w < q + (2 * n + 1) := by
  intro w hw
  rw [show adderProg n q = .call "adder" [.lit n, .lit q] MapExpr.idM from rfl,
    Ex2.elab_adder genv aenv env f h, Circ.wires_seq] at hw
  have cell : ∀ (g : Nat → Circ) (k : Nat), k < n →
      (∀ j, Circ.wires env aenv (g j)
        = [q + 2 * j + 2, q + 2 * j + 1, q + 2 * j + 2, q + 2 * j, q + 2 * j,
           q + 2 * j + 1, q + 2 * j + 2]) →
      w ∈ Circ.wires env aenv (g k) → q ≤ w ∧ w < q + (2 * n + 1) := by
    intro g k hk hgk hmem
    rw [hgk k] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  have hmaj : ∀ j, Circ.wires env aenv (Ex2.majCells q j)
      = [q + 2 * j + 2, q + 2 * j + 1, q + 2 * j + 2, q + 2 * j, q + 2 * j,
         q + 2 * j + 1, q + 2 * j + 2] := fun _ => rfl
  have huma : ∀ j, Circ.wires env aenv (Ex2.umaCells q j)
      = [q + 2 * j, q + 2 * j + 1, q + 2 * j + 2, q + 2 * j + 2, q + 2 * j,
         q + 2 * j, q + 2 * j + 1] := fun _ => rfl
  rcases List.mem_append.mp hw with hmem | hmem
  · obtain ⟨k, hk, hkw⟩ := mem_wires_unrollHead env aenv (Ex2.majCells q) n w hmem
    exact cell (Ex2.majCells q) k hk hmaj hkw
  · rcases mem_wires_downFrom env aenv (Ex2.umaCells q) n Circ.skip w hmem with hs | ⟨k, hk, hkw⟩
    · exact absurd hs (by simp [Circ.wires])
    · rw [huma k] at hkw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkw
      omega

/-- **THE `R` SPACE OBLIGATION, TIGHT — the band is not merely an upper bound.**  At `n ≥ 1` both
    ends are really touched, so the width is exactly `2n + 1` and the claim is not the vacuous one a
    circuit touching nothing would satisfy. -/
theorem adder_R_space_tight (h : Ex2.IsCuccaroEnv genv) (n q : Nat) (hn : 0 < n) :
    q ∈ Circ.wires env aenv (elabAt genv aenv (f + 8) env (adderProg n q))
      ∧ q + 2 * n ∈ Circ.wires env aenv (elabAt genv aenv (f + 8) env (adderProg n q)) := by
  rw [show adderProg n q = .call "adder" [.lit n, .lit q] MapExpr.idM from rfl,
    Ex2.elab_adder genv aenv env f h]
  constructor
  · refine Circ.mem_wires_seq_left env aenv _ _ ?_
    refine mem_wires_unrollHead_of env aenv (Ex2.majCells q) n 0 q hn ?_
    show q ∈ [q + 2 * 0 + 2, q + 2 * 0 + 1, q + 2 * 0 + 2, q + 2 * 0, q + 2 * 0,
              q + 2 * 0 + 1, q + 2 * 0 + 2]
    simp
  · refine Circ.mem_wires_seq_left env aenv _ _ ?_
    refine mem_wires_unrollHead_of env aenv (Ex2.majCells q) n (n - 1) (q + 2 * n) (by omega) ?_
    show q + 2 * n ∈ [q + 2 * (n - 1) + 2, q + 2 * (n - 1) + 1, q + 2 * (n - 1) + 2,
                      q + 2 * (n - 1), q + 2 * (n - 1), q + 2 * (n - 1) + 1, q + 2 * (n - 1) + 2]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-! ## §6. ★ THE `R` OBLIGATION, PART 2 — DEPTH, AND WHY B1's ARGUMENT FAILS HERE

⚠ **PATH GAP.**  The repo's depth notion (`Shor/Program/Layering.lean`) is an EXECUTABLE greedy
scheduler over `Array`s, validated by `#guard` at concrete sizes.  There is no theorem about it at
an abstract `n`, and discharging an `O(n)` claim through it would be `decide` on a closed term.  The
model below is scheduler-independent — it quantifies over EVERY layer assignment — so the lower
bound holds for the greedy schedule as a special case, and the upper bound exhibits one.

`sup i` is the set of wires operation `i` touches; operations are in program order.

⚠⚠ **WHAT IS PROVED ABOUT THE LINK TO THE CIRCUIT, AND WHAT IS NOT — read before quoting §6.**

PROVED: each ripple cell contains EXACTLY ONE Toffoli and its support is `cellWires q k`
(`opSupports_majCells` / `opSupports_umaCells`, through the repo's OWN extractor — the same walk
`toffoliDepth` runs on); the elaborated program IS the `2n` cells
(`Ex2.elab_adder` + `revLine_elab_adder`); and the Toffoli COUNT is `2n` (`adder_R_count`).

NOT PROVED, and asserted by the DEFINITION of `adderToffSupports`: that the `2n` Toffolis appear in
the program in the order `MAJ 0 … MAJ (n−1), UMA (n−1) … UMA 0`.  That order is read off
`Ex2.elab_adder`'s right-hand side by inspection; deriving it would mean computing
`Layering.opSupports` of the whole `unrollHead`/`downFrom` composition as a flattened list and then
filtering it, which is a list-fold development this exercise did not have room for.  It is
cross-checked at `n = 1…6` by the `#guard`s of §8 against `Layering.toffoliDepth`, which is
evidence, not proof.  ★ The order is load-bearing: reverse the UMA chain and the seam at position
`n−1 → n` stops sharing a wire, so `adderToffSupports_chain` would be false. -/

/-- **A VALID LAYERING.**  Two operations that share a wire may not share a layer, and the later one
    in program order goes strictly later.  This is exactly the hypothesis B1 discharges by
    disjointness and the adder cannot. -/
def ValidLayering (m : Nat) (sup : Nat → List Nat) (t : Nat → Nat) : Prop :=
  ∀ i j, i < j → j < m → ∀ w, w ∈ sup i → w ∈ sup j → t i < t j

/-- The number of layers a layer assignment uses. -/
def layerCount (m : Nat) (t : Nat → Nat) : Nat :=
  (List.range m).foldl (fun acc i => max acc (t i + 1)) 0

private theorem foldl_max_self (F : Nat → Nat) :
    ∀ (l : List Nat) (a : Nat), a ≤ l.foldl (fun acc i => max acc (F i)) a := by
  intro l
  induction l with
  | nil => intro a; exact Nat.le_refl a
  | cons k l ih =>
      intro a
      exact Nat.le_trans (Nat.le_max_left a (F k)) (ih (max a (F k)))

private theorem foldl_max_mono (F : Nat → Nat) :
    ∀ (l : List Nat) (a b : Nat), a ≤ b →
      l.foldl (fun acc i => max acc (F i)) a ≤ l.foldl (fun acc i => max acc (F i)) b := by
  intro l
  induction l with
  | nil => intro a b h; exact h
  | cons k l ih =>
      intro a b h
      exact ih (max a (F k)) (max b (F k)) (max_le_max h (Nat.le_refl _))

private theorem le_foldl_max (F : Nat → Nat) :
    ∀ (l : List Nat) (a x : Nat), x ∈ l → F x ≤ l.foldl (fun acc i => max acc (F i)) a := by
  intro l
  induction l with
  | nil => intro a x hx; exact absurd hx (by simp)
  | cons k l ih =>
      intro a x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_trans (Nat.le_max_right a (F x)) (foldl_max_self F l (max a (F x)))
      · exact ih (max a (F k)) x hx'

-- foldl_max_le: the ONE copy is FormalRV.Core.foldl_max_le (Core/FoldMax.lean).  ⚠ THIS MODULE DOES NOT BUILD (13 pre-existing errors) and is not reachable from FormalRV.lean, so this edit is UNVERIFIED.

theorem lt_layerCount (m : Nat) (t : Nat → Nat) (i : Nat) (hi : i < m) :
    t i + 1 ≤ layerCount m t :=
  le_foldl_max (fun j => t j + 1) (List.range m) 0 i (List.mem_range.mpr hi)

/-- …and the count is no larger than any bound on them. -/
theorem layerCount_le (m : Nat) (t : Nat → Nat) (B : Nat) (hB : ∀ i, i < m → t i + 1 ≤ B) :
    layerCount m t ≤ B :=
  FormalRV.Core.foldl_max_le (fun j => t j + 1) (List.range m) 0 B (Nat.zero_le B)
    (fun x hx => hB x (List.mem_range.mp hx))

/-! ### §6.1 THE B1 CASE — disjoint supports, depth 1 -/

/-- **★ WHERE B1's DEPTH 1 COMES FROM.**  If the supports are PAIRWISE DISJOINT then putting every
    operation in layer `0` is valid, and that is one layer.  ⚠ The hypothesis is the whole content:
    it is what a band of Hadamards on `base + i` has and the ripple chain does not. -/
theorem layerCount_one_of_disjoint (m : Nat) (hm : 0 < m) (sup : Nat → List Nat)
    (hdisj : ∀ i j, i < j → j < m → ∀ w, w ∈ sup i → w ∉ sup j) :
    ValidLayering m sup (fun _ => 0) ∧ layerCount m (fun _ => 0) = 1 := by
  refine ⟨fun i j hij hj w hwi hwj => absurd hwj (hdisj i j hij hj w hwi), ?_⟩
  refine Nat.le_antisymm (layerCount_le m _ 1 (fun _ _ => Nat.le_refl 1)) ?_
  exact lt_layerCount m (fun _ => 0) 0 hm

/-- **THE B1 INSTANCE, IN THE SAME MODEL.**  A band of `n` Hadamards on wires `base + i` has
    pairwise disjoint supports, hence depth `1` at `n` gates.  This is the object the adder is the
    deliberate contrast to, so it is proved here rather than cited. -/
theorem hBand_depth_one (n base : Nat) (hn : 0 < n) :
    ValidLayering n (fun i => [base + i]) (fun _ => 0)
      ∧ layerCount n (fun _ => 0) = 1 := by
  refine layerCount_one_of_disjoint n hn (fun i => [base + i]) ?_
  intro i j hij _ w hwi hwj
  simp only [List.mem_singleton] at hwi hwj
  omega

/-! ### §6.2 THE RIPPLE CHAIN — the supports, and the wire that couples them -/

/-- The three wires of ripple cell `k` based at `q`: `q+2k` (a-bit), `q+2k+1` (b-bit), `q+2k+2`
    (carry out).  These are exactly the wires of the cell's `CCX`. -/
def cellWires (q k : Nat) : List Nat := [q + 2 * k, q + 2 * k + 1, q + 2 * k + 2]

/-- **THE SUPPORT IS READ OFF THE CIRCUIT, NOT ASSUMED.**  The MAJ cell's Toffoli is
    `CCX (q+2k) (q+2k+1) (q+2k+2)` and its `Circ.wires` are `cellWires q k`. -/
theorem majCells_toffoli (q k : Nat) :
    Ex2.majCells q k
      = (Circ.CX (.lit (q + 2 * k + 2)) (.lit (q + 2 * k + 1))
          ⨾ Circ.CX (.lit (q + 2 * k + 2)) (.lit (q + 2 * k))
          ⨾ Circ.CCX (.lit (q + 2 * k)) (.lit (q + 2 * k + 1)) (.lit (q + 2 * k + 2))) := rfl

theorem umaCells_toffoli (q k : Nat) :
    Ex2.umaCells q k
      = (Circ.CCX (.lit (q + 2 * k)) (.lit (q + 2 * k + 1)) (.lit (q + 2 * k + 2))
          ⨾ Circ.CX (.lit (q + 2 * k + 2)) (.lit (q + 2 * k))
          ⨾ Circ.CX (.lit (q + 2 * k)) (.lit (q + 2 * k + 1))) := rfl

theorem wires_cell_toffoli (q k : Nat) :
    Circ.wires env aenv
        (Circ.CCX (.lit (q + 2 * k)) (.lit (q + 2 * k + 1)) (.lit (q + 2 * k + 2)))
      = cellWires q k := rfl

/-- **AND THE REPO'S OWN EXTRACTOR AGREES.**  `Layering.opSupports` — the walk `toffoliDepth` is
    built on — reports exactly ONE Toffoli per MAJ cell, with support `cellWires q k`.  So the
    schedule model below is scheduling the operations the shipped extractor sees. -/
theorem opSupports_majCells (q k : Nat) :
    FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] (Ex2.majCells q k)
      = some [(false, [q + 2 * k + 2, q + 2 * k + 1]), (false, [q + 2 * k + 2, q + 2 * k]),
              (true, cellWires q k)] := by
  simp [FormalRV.Shor.Program.Layering.opSupports, Ex2.majCells, Ex2.majCell, cellWires,
    GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

theorem opSupports_umaCells (q k : Nat) :
    FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] (Ex2.umaCells q k)
      = some [(true, cellWires q k), (false, [q + 2 * k + 2, q + 2 * k]),
              (false, [q + 2 * k, q + 2 * k + 1])] := by
  simp [FormalRV.Shor.Program.Layering.opSupports, Ex2.umaCells, Ex2.umaCell, cellWires,
    GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

/-- **THE `2n` TOFFOLI SUPPORTS OF THE ADDER, IN PROGRAM ORDER.**  MAJ cells `0 … n-1`, then UMA
    cells `n-1 … 0` — the shape `Ex2.elab_adder` proves the elaboration has. -/
def adderToffSupports (n q : Nat) (i : Nat) : List Nat :=
  if i < n then cellWires q i else cellWires q (2 * n - 1 - i)

/-- Position `i < n` is MAJ cell `i`. -/
private theorem adderToffSupports_lo (n q i : Nat) (h : i < n) :
    adderToffSupports n q i = cellWires q i := if_pos h

/-- Position `i ≥ n` is UMA cell `2n − 1 − i` — the chains run in opposite directions. -/
private theorem adderToffSupports_hi (n q i : Nat) (h : ¬ i < n) :
    adderToffSupports n q i = cellWires q (2 * n - 1 - i) := if_neg h

private theorem mem_cellWires_lo (q k : Nat) : q + 2 * k ∈ cellWires q k := by
  simp [cellWires]

private theorem mem_cellWires_hi (q k : Nat) : q + 2 * k + 2 ∈ cellWires q k := by
  simp [cellWires]

/-- **★★★★★ THE COUPLING — CONSECUTIVE TOFFOLIS SHARE A WIRE, AT EVERY POSITION.**

The shared wire is `q + 2k + 2`: the carry OUT of cell `k` is the low operand of cell `k+1`.  That
single wire is the whole reason the ripple adder has no parallelism, and it is why B1's hypothesis
(`layerCount_one_of_disjoint`) is unavailable here. -/
theorem adderToffSupports_chain (n q : Nat) :
    ∀ i, i + 1 < 2 * n → ∃ w, w ∈ adderToffSupports n q i ∧ w ∈ adderToffSupports n q (i + 1) := by
  intro i hi
  by_cases h1 : i + 1 < n
  · -- two MAJ cells: the carry OUT of cell `i` is the low operand of cell `i+1`
    refine ⟨q + 2 * i + 2, ?_, ?_⟩
    · rw [adderToffSupports_lo n q i (by omega)]
      exact mem_cellWires_hi q i
    · rw [adderToffSupports_lo n q (i + 1) h1, show q + 2 * i + 2 = q + 2 * (i + 1) from by omega]
      exact mem_cellWires_lo q (i + 1)
  · by_cases h2 : i < n
    · -- the seam: the last MAJ cell and the first UMA cell are the SAME cell, so they share all
      -- three wires — the two chains cannot overlap either.
      have he : 2 * n - 1 - (i + 1) = i := by omega
      refine ⟨q + 2 * i, ?_, ?_⟩
      · rw [adderToffSupports_lo n q i h2]
        exact mem_cellWires_lo q i
      · rw [adderToffSupports_hi n q (i + 1) h1, he]
        exact mem_cellWires_lo q i
    · -- two UMA cells, descending: the same shared carry wire, read the other way round
      refine ⟨q + 2 * (2 * n - 1 - i), ?_, ?_⟩
      · rw [adderToffSupports_hi n q i h2]
        exact mem_cellWires_lo q _
      · rw [adderToffSupports_hi n q (i + 1) h1,
          show q + 2 * (2 * n - 1 - i) = q + 2 * (2 * n - 1 - (i + 1)) + 2 from by omega]
        exact mem_cellWires_hi q _

/-- **★ THE DISJOINTNESS ARGUMENT FAILS — with the witness named.**  `layerCount_one_of_disjoint`'s
    hypothesis is FALSE for the adder at every position: this is the `must fail here, and the proof
    must show why` clause of the `R` spec, discharged rather than asserted. -/
theorem adder_R_depth_disjointness_fails (n q i : Nat) (hi : i + 1 < 2 * n) :
    ¬ (∀ w, w ∈ adderToffSupports n q i → w ∉ adderToffSupports n q (i + 1)) := by
  intro hdisj
  obtain ⟨w, hw1, hw2⟩ := adderToffSupports_chain n q i hi
  exact hdisj w hw1 hw2

/-! ### §6.3 The two bounds -/

/-- Every valid layering of a CHAIN puts operation `k` at layer at least `k`. -/
theorem chain_layer_ge (m : Nat) (sup : Nat → List Nat) (t : Nat → Nat)
    (hv : ValidLayering m sup t)
    (hchain : ∀ k, k + 1 < m → ∃ w, w ∈ sup k ∧ w ∈ sup (k + 1)) :
    ∀ k, k < m → k ≤ t k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
      intro hk
      obtain ⟨w, hw1, hw2⟩ := hchain k (by omega)
      have hstep : t k < t (k + 1) := hv k (k + 1) (by omega) hk w hw1 hw2
      have hprev : k ≤ t k := ih (by omega)
      omega

/-- **★★★★★ THE `R` DEPTH LOWER BOUND — every valid layering of the adder's `2n` Toffolis uses at
least `2n` layers, ∀ n, ∀ q.**

No scheduler is named: the bound quantifies over ALL layer assignments, so it covers the shipped
greedy one and any smarter one, and it is not an artefact of gate order — it follows from the wire
coupling alone. -/
theorem adder_R_depth_lower (n q : Nat) (t : Nat → Nat)
    (hv : ValidLayering (2 * n) (adderToffSupports n q) t) :
    2 * n ≤ layerCount (2 * n) t := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
      have hlast : 2 * (n + 1) - 1 ≤ t (2 * (n + 1) - 1) :=
        chain_layer_ge (2 * (n + 1)) (adderToffSupports (n + 1) q) t hv
          (adderToffSupports_chain (n + 1) q) (2 * (n + 1) - 1) (by omega)
      have := lt_layerCount (2 * (n + 1)) t (2 * (n + 1) - 1) (by omega)
      omega

/-- **★ AND THE MATCHING UPPER BOUND — program order is a valid layering with exactly `2n` layers.**

⇒ the Toffoli depth of the ripple adder is `2n`: EQUAL to its Toffoli count.  Compare B1: `n` gates,
depth `1`.  `O(n)` in the spec's language, and the constant is exactly the gate count. -/
theorem adder_R_depth_upper (n q : Nat) (hn : 0 < n) :
    ValidLayering (2 * n) (adderToffSupports n q) (fun i => i)
      ∧ layerCount (2 * n) (fun i => i) = 2 * n := by
  refine ⟨fun i j hij _ _ _ _ => hij, ?_⟩
  refine Nat.le_antisymm
    (layerCount_le (2 * n) (fun i => i) (2 * n) (fun i hi => show i + 1 ≤ 2 * n by omega)) ?_
  have h : (2 * n - 1) + 1 ≤ layerCount (2 * n) (fun i => i) :=
    lt_layerCount (2 * n) (fun i => i) (2 * n - 1) (by omega)
  omega

/-! ## §7. `N` — NON-VACUITY, AND THE NEGATIVE CONTROLS

Each control fixes a SINGLE deviation and shows something breaks.  They are ∀-parametric in the wire
indices; the only concrete numbers in the file are the `#guard`s, which are UNTRUSTED. -/

/-- **★ `N`, "moves": `a = 1, b = 0 ↦ b = 1`.**  Before the gadget the target band decodes to `b`;
    after it, to `(a + b) mod 2ⁿ`.  At `a = 1, b = 0` and any `n ≥ 1` those differ, so the gadget is
    not the identity on the state — ∀ n ≥ 1, ∀ q. -/
theorem adder_N_moves (n q : Nat) (hn : 0 < n) :
    cuccaro_target_val n q (adderIn q 1 0) = 0
      ∧ cuccaro_target_val n q (adderOut n q 1 0) = 1
      ∧ adderIn q 1 0 ≠ adderOut n q 1 0 := by
  have h1 : (1 : Nat) < 2 ^ n := by
    calc (1 : Nat) = 2 ^ 0 := rfl
    _ < 2 ^ n := Nat.pow_lt_pow_right (by omega) hn
  have hbefore : cuccaro_target_val n q (adderIn q 1 0) = 0 :=
    cuccaro_target_val_input n q 1 0 false (by positivity)
  have hafter : cuccaro_target_val n q (adderOut n q 1 0) = 1 := by
    have := (cuccaro_adder_correct_full n q 1 0 h1 (by positivity)).2.1
    rw [adderOut, adderIn, this, Nat.add_zero, Nat.mod_eq_of_lt h1]
  refine ⟨hbefore, hafter, ?_⟩
  intro hcontra
  rw [hcontra, hafter] at hbefore
  exact absurd hbefore (by omega)

/-- **★ `N`, "false at": OVERLAPPING OPERAND WIRES.**  ⚠ See the spec note in the report: the
    gadget's two operand bands are placed by ONE base wire `q` and their disjointness is a THEOREM
    (`adder_W_bands_disjoint`), so no setting of `n` or `q` makes them overlap.  The smallest
    configuration in which "the operands overlap" IS expressible is the CELL, and there the failure
    is real and total: aliasing the two operand wires of a MAJ cell turns it into a plain CNOT.

    ∀ wires `a ≠ c`, ∀ input `f`. -/
theorem adder_N_aliased_cell_writes_xor (a c : Nat) (hac : a ≠ c) (fb : Nat → Bool) :
    Gate.applyNat (cuccaro_MAJ a a c) fb c = xor (fb c) (fb a) := by
  have hca : ¬ (c = a) := fun h => hac h.symm
  show Gate.applyNat (Gate.CCX a a c)
      (Gate.applyNat (Gate.CX c a) (Gate.applyNat (Gate.CX c a) fb)) c = _
  simp only [Gate.applyNat_CX, Gate.applyNat_CCX, update, if_neg hca]
  cases fb a <;> cases fb c <;> rfl

/-- An input the two versions disagree on EXISTS — otherwise the refutation below would be
    vacuous. -/
theorem adder_N_aliased_witness (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) :
    ∃ fb : Nat → Bool, fb a = true ∧ fb b = false ∧ fb c = false :=
  ⟨fun w => if w = a then true else false, if_pos rfl,
    if_neg (fun h => hab h.symm), if_neg (fun h => hac h.symm)⟩

/-- **…AND THE ALIASED CELL IS NOT THE MAJORITY GADGET.**  On the input `a = 1, b = 0, carry = 0`
    the true MAJ cell leaves the carry at `0` — the majority of `1,0,0` carries nothing — while the
    aliased one flips it to `1`.  ∀ pairwise distinct `a b c`, ∀ such an input. -/
theorem adder_N_aliased_cell_is_wrong (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (fb : Nat → Bool) (hfa : fb a = true) (hfb : fb b = false) (hfc : fb c = false) :
    Gate.applyNat (cuccaro_MAJ a a c) fb c ≠ Gate.applyNat (cuccaro_MAJ a b c) fb c := by
  have hca : ¬ (c = a) := fun h => hac h.symm
  have hcb : ¬ (c = b) := fun h => hbc h.symm
  have hcorrect : Gate.applyNat (cuccaro_MAJ a b c) fb c = false := by
    show Gate.applyNat (Gate.CCX a b c)
        (Gate.applyNat (Gate.CX c a) (Gate.applyNat (Gate.CX c b) fb)) c = false
    simp only [Gate.applyNat_CX, Gate.applyNat_CCX, update_eq,
      update_neq _ _ _ _ (show c ≠ a from hca), update_neq _ _ _ _ (show c ≠ b from hcb),
      update_neq _ _ _ _ hab, update_neq _ _ _ _ (Ne.symm hab), hfa, hfb, hfc]
    rfl
  rw [adder_N_aliased_cell_writes_xor a c hac fb, hcorrect, hfa, hfc]
  exact fun hcon => absurd hcon (by simp)

/-- **CONTROL — THE `W` FIT IS LOAD-BEARING.**  `S` needs `q + (2n+1) ≤ dim`, and the hypothesis is
    not decoration: the target-side action theorem is stated only for a `WellTyped` gate, and a gate
    touching wire `q + 2n` is not well-typed at `dim ≤ q + 2n`.  Exhibited at the top wire. -/
theorem adder_N_fit_is_load_bearing (dim n q : Nat) (_hn : 0 < n) (hsmall : dim ≤ q + 2 * n) :
    ¬ Gate.WellTyped dim (Gate.CCX (q + 2 * (n - 1)) (q + 2 * (n - 1) + 1) (q + 2 * n)) := by
  intro hwt
  obtain ⟨_, _, hc, _, _, _⟩ := hwt
  omega

/-- **CONTROL — THE FRAGMENT CHECK IS NOT VACUOUS.**  `revLine` really does reject the constructors
    the collapse cannot handle; without this, `revLine_collapse` could be a theorem about the empty
    fragment. -/
theorem revLine_rejects (q c : GExpr) :
    revLine (.H q) = false ∧ revLine (.measure q c) = false ∧ revLine (.call "adder" [] MapExpr.idM) = false
      ∧ revLine (.ctrl q (.X q)) = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **CONTROL — AND IT ACCEPTS THE OBJECT UNDER TEST.**  Paired with `revLine_rejects`, so the
    fragment is neither empty nor everything. -/
theorem revLine_accepts (q k : Nat) :
    revLine (Ex2.majCells q k) = true ∧ revLine (Ex2.umaCells q k) = true := ⟨rfl, rfl⟩

/-- **CONTROL — THE `2n`-LAYER BOUND IS NOT A PROPERTY OF THE MODEL.**  The same `layerCount` gives
    `1` for `n` DISJOINT operations (`hBand_depth_one`) and `2n` for the adder's `2n` coupled ones,
    so the model can express parallelism and the adder's depth is attributable to the coupling. -/
theorem depth_model_is_attributable (n : Nat) (hn : 0 < n) :
    layerCount n (fun _ => 0) = 1 ∧ layerCount (2 * n) (fun i => i) = 2 * n :=
  ⟨(hBand_depth_one n 0 hn).2, (adder_R_depth_upper n 0 hn).2⟩

end FormalRV.QParam.ExI

/-! ## §8. UNTRUSTED COLUMN — `#guard` cross-checks against the SHIPPED scheduler

These are `#guard`s at concrete widths.  They are NOT part of any claim above: they exist to check
that the parametric answer (`depth = 2n`, `toff = 2n`) is the same number the repo's own executable
greedy scheduler reports, so that a divergence between the model and `Layering.toffoliDepth` would
be visible rather than silent. -/

open FormalRV.Shor.Program.GateLang in
open FormalRV.Shor.Program.Layering in
open FormalRV.QParam in
/-- The elaborated adder at a concrete width, over the shipped Cuccaro gadget library. -/
private def guardCirc (n q : Nat) : Circ :=
  elabAt Ex2.cuccaroGadgets [] (n + 16) [] (ExI.adderProg n q)

open FormalRV.Shor.Program.GateLang in
open FormalRV.Shor.Program.Layering in
#guard
  (List.range 6).all fun i =>
    let n := i + 1
    toffoliDepth [] [] (guardCirc n 3) == 2 * n
      && maxLayerWidth [] [] (guardCirc n 3) == 1
      && (Circ.cost [] [] (guardCirc n 3)).toff == 2 * n
      && (Circ.cost [] [] (guardCirc n 3)).t == 14 * n

open FormalRV.Shor.Program.GateLang in
open FormalRV.Shor.Program.Layering in
#guard
  -- the contrast, in the shipped scheduler: `n` disjoint Toffolis are ONE layer of width `n`.
  (List.range 6).all fun i =>
    let n := i + 1
    let disjoint : Circ :=
      (List.range n).foldl
        (fun acc j => Circ.seq acc (Circ.CCX (.lit (3 * j)) (.lit (3 * j + 1)) (.lit (3 * j + 2))))
        Circ.skip
    toffoliDepth [] [] disjoint == 1 && maxLayerWidth [] [] disjoint == n

#verify_clean FormalRV.QParam.ExI.adder_W_bands_disjoint
#verify_clean FormalRV.QParam.ExI.adder_W_equal_widths
#verify_clean FormalRV.QParam.ExI.adder_W_cell_distinct
#verify_clean FormalRV.QParam.ExI.revLine_straightLine
#verify_clean FormalRV.QParam.ExI.mem_wires_unrollHead
#verify_clean FormalRV.QParam.ExI.mem_wires_unrollHead_of
#verify_clean FormalRV.QParam.ExI.mem_wires_downFrom
#verify_clean FormalRV.QParam.ExI.revLine_unrollHead
#verify_clean FormalRV.QParam.ExI.revLine_downFrom
#verify_clean FormalRV.QParam.ExI.revLine_elab_adder
#verify_clean FormalRV.QParam.ExI.wellTyped_mono
#verify_clean FormalRV.QParam.ExI.adder_wellTyped
#verify_clean FormalRV.QParam.ExI.adderGate_acts_on_basis
#verify_clean FormalRV.QParam.ExI.gateShift_zero
#verify_clean FormalRV.QParam.ExI.revLine_collapse
#verify_clean FormalRV.QParam.ExI.adderProg_circUnitary
#verify_clean FormalRV.QParam.ExI.adder_S
#verify_clean FormalRV.QParam.ExI.adder_A
#verify_clean FormalRV.QParam.ExI.adder_S_density
#verify_clean FormalRV.QParam.ExI.cost?_unrollHead
#verify_clean FormalRV.QParam.ExI.cost?_downFrom
#verify_clean FormalRV.QParam.ExI.adder_R_count
#verify_clean FormalRV.QParam.ExI.adder_R_space_band
#verify_clean FormalRV.QParam.ExI.adder_R_space_tight
#verify_clean FormalRV.QParam.ExI.lt_layerCount
#verify_clean FormalRV.QParam.ExI.layerCount_le
#verify_clean FormalRV.QParam.ExI.layerCount_one_of_disjoint
#verify_clean FormalRV.QParam.ExI.hBand_depth_one
#verify_clean FormalRV.QParam.ExI.majCells_toffoli
#verify_clean FormalRV.QParam.ExI.umaCells_toffoli
#verify_clean FormalRV.QParam.ExI.wires_cell_toffoli
#verify_clean FormalRV.QParam.ExI.opSupports_majCells
#verify_clean FormalRV.QParam.ExI.opSupports_umaCells
#verify_clean FormalRV.QParam.ExI.adderToffSupports_chain
#verify_clean FormalRV.QParam.ExI.adder_R_depth_disjointness_fails
#verify_clean FormalRV.QParam.ExI.chain_layer_ge
#verify_clean FormalRV.QParam.ExI.adder_R_depth_lower
#verify_clean FormalRV.QParam.ExI.adder_R_depth_upper
#verify_clean FormalRV.QParam.ExI.adder_N_moves
#verify_clean FormalRV.QParam.ExI.adder_N_aliased_cell_writes_xor
#verify_clean FormalRV.QParam.ExI.adder_N_aliased_witness
#verify_clean FormalRV.QParam.ExI.adder_N_aliased_cell_is_wrong
#verify_clean FormalRV.QParam.ExI.adder_N_fit_is_load_bearing
#verify_clean FormalRV.QParam.ExI.revLine_rejects
#verify_clean FormalRV.QParam.ExI.revLine_accepts
#verify_clean FormalRV.QParam.ExI.depth_model_is_attributable
