import FormalRV.Examples.Grover.Ancilla
import FormalRV.Examples.Grover.L2
import FormalRV.Examples.Grover.Read
import FormalRV.Verifier.ProofGate

/-!
# Grover initial state and `k`-loop on the program's own lowering

This module proves that the opening Hadamard band of the lowered Grover program maps `|0…0⟩` to the uniform
`superOf` state (`uniformBand_outer_eq_superOf`, `grover_hBand_makes_uniform`) and that the `k`-loop applies
L1's iterate `k` times at an abstract trip count, through the amplitude-rail transport predicates `PSk` and
`KSk` and the loop rule `ks_unrollAsc` (the counterpart of the `KZ` calculus of `Ancilla`). Combined with the
amplitude recurrence from the uniform vector (`iterate_l1Update_uniform`) and the record-band read-off, this
gives `grover_S_of_trip_body`, and `grover_S_of_tripBody` reduces `grover_S` to the single hypothesis
`GroverTripBody`, that one trip of the `k`-loop is L1's iterate. Anti-vacuity controls such as
`control_trip_body_lowers` and `control_one_trip_changes_the_value` close the file.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.Grover.Init

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParam.Ex1 (bandMat bandAssign uniformBand zeroKet hBandCom)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Grover.Spec
open FormalRV.Examples.Grover.Spec.L1
open FormalRV.Examples.Grover.Spec.L2
open Matrix

/-! ## §A. The uniform band state is `superOf` at the uniform amplitude. -/

theorem uniformAmp_eq (n x : Nat) :
    uniformAmp n x = (1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ) := by
  show ((1 / Real.sqrt ((2:ℝ) ^ n) : ℝ) : ℂ) = _
  push_cast
  rfl

theorem uniformBand_outer_eq_superOf (dim base n : Nat) :
    uniformBand dim base n * (uniformBand dim base n)ᴴ
      = superOf dim (Finset.range (2 ^ n)) (uniformAmp n) (bandAssign base n) := by
  show (((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) •
        ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssign base n x))
      * (((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) •
        ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssign base n x))ᴴ
    = ∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
        (uniformAmp n x * star (uniformAmp n y)) • outerOf dim (bandAssign base n x)
          (bandAssign base n y)
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_sum, Matrix.sum_mul]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [uniformAmp_eq, uniformAmp_eq]
  rfl

/-! ## §B. (a) — the opening `H` band on `|0…0⟩`, on the program's own lowering. -/

/-- The state half: the shipped `hBandCom` takes `|0…0⟩⟨0…0|` to the uniform `superOf`. -/
theorem hBandCom_on_zeros_superOf (dim base n : Nat) (hfit : base + n ≤ dim) :
    c_eval (hBandCom dim base n) (pureOf dim (fun _ => false))
      = superOf dim (Finset.range (2 ^ n)) (uniformAmp n) (bandAssign base n) := by
  show c_eval (hBandCom dim base n) (zeroKet dim * (zeroKet dim)ᴴ) = _
  rw [FormalRV.QParam.Ex1.hBandCom_makes_uniform dim base n hfit,
    uniformBand_outer_eq_superOf]

/-- `hBandCom` is a left fold, the shape `FormalRV.Examples.Grover.Spec.hBand_lowers_eq` produces. -/
theorem hBandCom_eq_foldl (dim base : Nat) : ∀ m : Nat,
    hBandCom dim base m
      = (List.range m).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (base + k)))) Com.cskip := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append]
      show Com.useq (hBandCom dim base k) (Com.embedU (BaseUCom.H (base + k))) = _
      rw [ih]
      rfl

/-- The elaborated `H` band lowers to `hBandCom` at the offset — the equational companion of
    `FormalRV.Examples.Grover.Spec.hBand_lowers`, at abstract `off`, abstract band expression. -/
theorem hBand_is_hBandCom {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (g off : Nat) (nE : GExpr) :
    (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom aenv dim env off
      = some (hBandCom dim off (nE.eval env aenv)) := by
  rw [FormalRV.Examples.Grover.Spec.hBand_lowers_eq aenv env g off nE, hBandCom_eq_foldl]
  congr 1
  show (List.range (nE.eval env aenv - 0)).foldl
      (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (off + (0 + k))))) Com.cskip
    = (List.range (nE.eval env aenv)).foldl
      (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (off + k)))) Com.cskip
  simp only [Nat.sub_zero, Nat.zero_add]

/-- (a), at Grover's own environment and offset `0`. -/
theorem grover_hBand_makes_uniform (dim n k s anc rec g : Nat) (hfit : n ≤ dim)
    (Ch : BaseCom dim)
    (hC : (elabAt groverGenv [] (g + 2) (groverEnv n k s anc rec)
            (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))).toBaseCom []
            dim (groverEnv n k s anc rec) 0 = some Ch) :
    c_eval Ch (pureOf dim (fun _ => false))
      = superOf dim (Finset.range (2 ^ n)) (uniformAmp n) (bandAssign 0 n) := by
  have hEq : Ch = hBandCom dim 0 n :=
    Option.some.inj (hC.symm.trans
      (hBand_is_hBandCom [] (groverEnv n k s anc rec) g 0 (.var "n")))
  rw [hEq]
  exact hBandCom_on_zeros_superOf dim 0 n (by omega)

/-! ## §C. (b) — the `k`-loop at abstract trip count.

Mirrors `GroverAncilla`'s `PZ`/`KZ`/`kz_unrollAsc` exactly, on the amplitude rail: `PSk … m C`
says the lowered `C` advances the band amplitudes by `m` applications of L2's `l1Update`. -/

/-- The per-`BaseCom` predicate. -/
def PSk (dim base n s m : Nat) (C : BaseCom dim) : Prop :=
  ∀ α : Nat → ℂ,
    c_eval C (superOf dim (Finset.range (2 ^ n)) α (bandAssign base n))
      = superOf dim (Finset.range (2 ^ n)) ((l1Update n s)^[m] α) (bandAssign base n)

/-- The per-`Circ` predicate: refusal-satisfiable exactly as `KZ` is, and §E pins a real `C`. -/
def KSk (dim base n s m : Nat) (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (c : Circ) : Prop :=
  ∀ C : BaseCom dim, c.toBaseCom aenv dim envL off = some C → PSk dim base n s m C

theorem psk_cskip (dim base n s : Nat) : PSk dim base n s 0 (Com.cskip : BaseCom dim) :=
  fun _ => rfl

theorem psk_useq {dim base n s m₁ m₂ : Nat} {a b : BaseCom dim}
    (ha : PSk dim base n s m₁ a) (hb : PSk dim base n s m₂ b) :
    PSk dim base n s (m₁ + m₂) (Com.useq a b) := by
  intro α
  show c_eval b (c_eval a _) = _
  rw [ha α, hb _, ← Function.iterate_add_apply, Nat.add_comm]

theorem ks_skip {dim base n s : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) :
    KSk dim base n s 0 aenv envL off Circ.skip := by
  intro C hC
  have h : (Com.cskip : BaseCom dim) = C := Option.some.inj hC
  cases h
  exact psk_cskip dim base n s

theorem ks_seq {dim base n s m₁ m₂ : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat}
    {a b : Circ} (ha : KSk dim base n s m₁ aenv envL off a)
    (hb : KSk dim base n s m₂ aenv envL off b) :
    KSk dim base n s (m₁ + m₂) aenv envL off (a ⨾ b) := by
  intro C hC
  obtain ⟨Ca, Cb, hA, hB, rfl⟩ := FormalRV.QParamSpec.BasisAncillaFreshness.lower_seq_inv aenv hC
  exact psk_useq (ha Ca hA) (hb Cb hB)

/-- **`KSk` is an instance of the one traversal** (`FormalRV/QParamSpec/Core/Ledger.lean`) — the `Nat`
    addition ledger.  The carrier is the iterate count, so `⨾` adds and `skip` is `0`; that is
    the whole content of "the loop advances the amplitudes once per trip". -/
def ksLedger (dim base n s : Nat) (aenv : ArrEnv) (envL : VarEnv) (off : Nat) :
    FormalRV.QParamSpec.Core.Ledger Nat :=
  FormalRV.QParamSpec.Core.Ledger.ofNat (fun c m => KSk dim base n s m aenv envL off c)
    (ks_skip aenv envL off) (fun ha hb => ks_seq ha hb)

/-- **The loop rule at abstract trip count.**  `m` is a variable; nothing is unrolled at a
    number.  The exact mirror of `FormalRV.Examples.Grover.Ancilla.kz_unrollAsc` — and now literally the same
    theorem, at a different carrier: `Nat`-addition here, `Unit` there. -/
theorem ks_unrollAsc {dim base n s : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat}
    {g : Nat → Circ} :
    ∀ m : Nat, (∀ i, i < m → KSk dim base n s 1 aenv envL off (g i)) →
      KSk dim base n s m aenv envL off (FormalRV.QParam.unrollAsc g m) :=
  (ksLedger dim base n s aenv envL off).unrollAsc (fun _ => 1) (fun m => m) rfl (fun _ => rfl)

/-- **(b) On the language's own `forRange`.**  A `for t in 0 ..< kE` loop whose body is one
    Grover iterate advances the amplitudes by `kE.eval` applications of `l1Update`. -/
theorem ks_forRange_zero_lo {dim base n s : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat}
    (env : VarEnv) (g : Nat) (t : String) (kE : GExpr) (body : Circ)
    (hbody : ∀ i, i < kE.eval env aenv →
      KSk dim base n s 1 aenv envL off (elabAt groverGenv aenv g ((t, 0 + i) :: env) body)) :
    KSk dim base n s (kE.eval env aenv) aenv envL off
      (elabAt groverGenv aenv (g + 1) env (Circ.forRange t (.lit 0) kE body)) := by
  rw [FormalRV.QParam.elab_forRange]
  show KSk dim base n s (kE.eval env aenv) aenv envL off
    (FormalRV.QParam.unrollAsc
      (fun i => elabAt groverGenv aenv g ((t, 0 + i) :: env) body) (kE.eval env aenv - 0))
  rw [Nat.sub_zero]
  exact ks_unrollAsc _ hbody

/-! ## §D. The amplitude iterate from the uniform vector.

L2 gives one step (`l1Update_twoValR`), with a global sign per step.  Here it is iterated at
abstract `k`; the accumulated sign `(-1)^k` is carried explicitly rather than being cancelled by
`superOf_neg`, because §E reads a single amplitude, not a state. -/

theorem l1Update_smul (n s : Nat) (c : ℂ) (α : Nat → ℂ) :
    l1Update n s (fun x => c * α x) = fun x => c * l1Update n s α x := by
  have hsum : (∑ y ∈ Finset.range (2 ^ n), (if y = s then -(c * α y) else c * α y))
      = c * ∑ y ∈ Finset.range (2 ^ n), (if y = s then -(α y) else α y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : y = s
    · rw [ite_eq_left hy, ite_eq_left hy, mul_neg]
    · rw [ite_eq_right hy, ite_eq_right hy]
  funext x
  show (if x = s then -(c * α x) else c * α x)
      - 2 * ((∑ y ∈ Finset.range (2 ^ n), (if y = s then -(c * α y) else c * α y))
          / ((2 : ℂ) ^ n))
    = c * ((if x = s then -(α x) else α x)
      - 2 * ((∑ y ∈ Finset.range (2 ^ n), (if y = s then -(α y) else α y)) / ((2 : ℂ) ^ n)))
  rw [hsum]
  by_cases hx : x = s
  · rw [ite_eq_left hx, ite_eq_left hx]; ring
  · rw [ite_eq_right hx, ite_eq_right hx]; ring

theorem groverAmp_succ (n k : Nat) :
    L3.groverAmp n (k + 1) = L3.rawStep ((2 : ℝ) ^ n) (L3.groverAmp n k) := by
  show (L3.rawStep ((2 : ℝ) ^ n))^[k + 1] _ = _
  rw [Function.iterate_succ_apply']
  rfl

/-- **`k` applications of L1's amplitude update to the uniform vector.**  Abstract `k`. -/
theorem iterate_l1Update_uniform (n s : Nat) (hs : s < 2 ^ n) : ∀ k : Nat,
    (l1Update n s)^[k] (uniformAmp n)
      = fun x => (-1 : ℂ) ^ k * twoValR s (L3.groverAmp n k) x := by
  intro k
  induction k with
  | zero =>
      funext x
      rw [Function.iterate_zero_apply, pow_zero, one_mul]
      show uniformAmp n x = twoValR s ((L3.rawStep ((2:ℝ) ^ n))^[0] _) x
      rw [Function.iterate_zero_apply, twoValR_start n s]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have h1 : l1Update n s (fun x => (-1 : ℂ) ^ k * twoValR s (L3.groverAmp n k) x)
          = fun x => (-1 : ℂ) ^ k * l1Update n s (twoValR s (L3.groverAmp n k)) x :=
        l1Update_smul n s _ _
      rw [h1, l1Update_twoValR n s hs]
      funext x
      rw [groverAmp_succ, pow_succ]
      ring

/-! ## §E. (a) ∘ (b) ∘ read — on the program's own lowering.

The only hypothesis beyond `GroverW` is `hbody`: the one trip of the `k`-loop, as the program
elaborates it, is L1's iterate.  That is L1's third residual (`GroverIterate.lean:46`), untouched
here and stated as a hypothesis rather than assumed silently. -/

theorem grover_S_of_trip_body (dim n k s anc rec : Nat) (hW : GroverW dim n k s anc rec)
    (hbody : ∀ i, i < k → KSk dim 0 n s 1 [] (groverEnv n k s anc rec) 0
      (elabAt groverGenv [] 29 (("t", 0 + i) :: groverEnv n k s anc rec)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)))
    (C : BaseCom dim)
    (hC : (elabAt groverGenv [] (groverFuel (groverEnv n k s anc rec))
            (groverEnv n k s anc rec) groverProg).toBaseCom [] dim
            (groverEnv n k s anc rec) 0 = some C) :
    readsProb dim (rec + n) n s (c_eval C (pureOf dim (fun _ => false)))
      = ((groverProb n k : ℝ) : ℂ) := by
  have hn := hW.hn
  have hs := hW.hs
  have hanc := hW.hanc
  have hrec := hW.hrec
  have hdim := hW.hdim
  -- 1.  Peel the program's two `⨾`s at the elaborate.
  rw [show (elabAt groverGenv [] (groverFuel (groverEnv n k s anc rec))
        (groverEnv n k s anc rec) groverProg)
      = elabAt groverGenv [] (30 + 1 + 1) (groverEnv n k s anc rec)
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "t" (.lit 0) (.var "k")
              (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
                ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.mzInto (.var "i")
                (((GExpr.var "rec").add (.var "n")).add (.var "i")))) from rfl,
    FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq] at hC
  obtain ⟨Ch, Crest, hCh, hCrest, rfl⟩ := FormalRV.QParamSpec.BasisAncillaFreshness.lower_seq_inv [] hC
  obtain ⟨Cloop, Crec, hCloop, hCrec, rfl⟩ := FormalRV.QParamSpec.BasisAncillaFreshness.lower_seq_inv [] hCrest
  -- 2.  (a): the opening band makes the uniform `superOf`.
  have hstate0 : c_eval Ch (pureOf dim (fun _ => false))
      = superOf dim (Finset.range (2 ^ n)) (uniformAmp n) (bandAssign 0 n) :=
    grover_hBand_makes_uniform dim n k s anc rec 29 (by omega) Ch hCh
  -- 3.  (b): the `k`-loop advances the amplitudes `k` times.
  have hloop : PSk dim 0 n s k Cloop := by
    refine ks_forRange_zero_lo (groverEnv n k s anc rec) 29 "t" (.var "k")
      (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
        ⨾ FormalRV.QParamSpec.Programs.groverDiffusion) ?_ Cloop hCloop
    intro i hi
    exact hbody i hi
  -- 4.  Compose, then read.
  show readsProb dim (rec + n) n s (c_eval Crec (c_eval Cloop (c_eval Ch _))) = _
  -- `hdim` (`rec + n + n ≤ dim`) is handed over verbatim: the read lemma's old separation
  -- hypothesis `n ≤ rec` was discharged here by `omega` and is gone, because at band base
  -- `rec + n` it reads `n ≤ rec + n` and no caller could fail it.
  rw [hstate0, hloop _,
    FormalRV.Examples.Grover.Spec.Read.grover_readsProb_of_premeasurement dim n k s anc rec 25
      hdim hs _ Crec hCrec,
    iterate_l1Update_uniform n s hs k]
  -- 5.  The amplitude at `s`, squared.
  show ((-1 : ℂ) ^ k * twoValR s (L3.groverAmp n k) s)
      * star ((-1 : ℂ) ^ k * twoValR s (L3.groverAmp n k) s) = _
  rw [marked_amp_eq n s k, FormalRV.Examples.Grover.Spec.L3.groverProb_eq_sq hn k]
  have hstar : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
    rw [star_pow]; norm_num
  rw [star_mul', hstar, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring_nf
  rw [mul_comm k 2, pow_mul]
  norm_num

/-! ## §E'. The residual, named — and `grover_S` reduced to it.

`GroverTripBody` is **not proved here**.  It is L1's third residual
(`GroverIterate.lean:46`: "nothing here says the PROGRAM's lowering is these matrices") in exactly
the shape §C consumes.  `GroverL2.mcz_l1Step` supplies `L1Step (mczG …)` ∀ `n ≥ 2` — i.e. the
matrix — so what is owed is the identification of the trip body's `c_eval` with `conjBy (mczG …)`,
nothing about amplitudes. -/

/-- The one residual §E consumes: one trip of the program's `k`-loop is L1's iterate. -/
def GroverTripBody : Prop :=
  ∀ (dim n k s anc rec : Nat), GroverW dim n k s anc rec → ∀ i, i < k →
    KSk dim 0 n s 1 [] (groverEnv n k s anc rec) 0
      (elabAt groverGenv [] 29 (("t", 0 + i) :: groverEnv n k s anc rec)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))

/-- **`grover_S` — the shipped `def`, unedited — follows from `GroverTripBody` alone.**
    (a) and (b) and the read-off are discharged; nothing else is assumed. -/
theorem grover_S_of_tripBody (h : GroverTripBody) : FormalRV.Examples.Grover.Spec.grover_S := by
  intro dim env _hw C hC n k s anc rec henv hW
  subst henv
  exact grover_S_of_trip_body dim n k s anc rec hW
    (fun i hi => h dim n k s anc rec hW i hi) C hC

/-! ## §F. Anti-vacuity controls. -/

/-- Control 1 — `hbody`'s `∀ C, … = some C → …` is never discharged against `none`: the trip
    body, at the fuel §E hands it, lowers.  ∀ `n k s anc rec i`, ∀ `dim`. -/
theorem control_trip_body_lowers {dim : Nat} (n k s anc rec i : Nat) :
    ∃ Cb : BaseCom dim,
      (elabAt groverGenv [] 29 (("t", 0 + i) :: groverEnv n k s anc rec)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).toBaseCom [] dim (groverEnv n k s anc rec) 0
        = some Cb := by
  refine Option.isSome_iff_exists.mp ?_
  show ((elabAt groverGenv [] (28 + 1) (("t", 0 + i) :: groverEnv n k s anc rec)
      (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
        ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).toBaseCom [] dim
      (groverEnv n k s anc rec) 0).isSome = true
  rw [FormalRV.QParam.elab_seq]
  exact FormalRV.QParamSpec.lower_seq [] (FormalRV.Examples.Grover.Spec.groverOracle_lowers [] _ _ 16 0 _ _ _)
    (FormalRV.Examples.Grover.Spec.groverDiffusion_lowers [] _ _ 15 0)

/-- Control 2 — one trip is not the identity on amplitudes, so `KSk … 1` is a real constraint
    and §C is not iterating `id`.  (L2's own control, at `Function.iterate 1`.) -/
theorem control_one_trip_is_not_the_identity :
    (l1Update 2 0)^[1] (uniformAmp 2) ≠ uniformAmp 2 := by
  rw [Function.iterate_one]
  exact control_l1Update_not_identity

/-- Control 3 — (a)'s premise is met by a real lowering, and the `BaseCom` is pinned. -/
theorem control_hBand_lowering_exists (dim n k s anc rec : Nat) :
    ∃ Ch : BaseCom dim,
      (elabAt groverGenv [] (29 + 2) (groverEnv n k s anc rec)
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))).toBaseCom []
        dim (groverEnv n k s anc rec) 0 = some Ch ∧ Ch = hBandCom dim 0 n :=
  ⟨_, hBand_is_hBandCom [] (groverEnv n k s anc rec) 29 0 (.var "n"), rfl⟩

/-- Control 4 — the opening band really spreads the amplitude.  At zero trips the read-off is
    `2^(-n)`, not `1`: if (a) had produced `|0…0⟩` the value would be `1` at `s = 0`. -/
theorem control_zero_trips_value (n : Nat) (hn : 2 ≤ n) :
    groverProb n 0 = (1 / Real.sqrt ((2 : ℝ) ^ n)) ^ 2 := by
  rw [FormalRV.Examples.Grover.Spec.L3.groverProb_eq_sq hn 0]
  rfl

theorem control_zero_trips_is_not_certainty : groverProb 2 0 ≠ 1 := by
  rw [control_zero_trips_value 2 (by norm_num)]
  have h : Real.sqrt ((2 : ℝ) ^ (2 : Nat)) = 2 := by
    rw [show ((2 : ℝ) ^ (2 : Nat)) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h]
  norm_num

/-- Control 5 — the `k`-loop is load-bearing: the value at `k = 1` differs from `k = 0`, so §C's
    abstract trip count is not transporting a constant. -/
theorem control_one_trip_changes_the_value : groverProb 2 1 ≠ groverProb 2 0 := by
  have h1 : groverProb 2 1 = 1 := by
    rw [FormalRV.Examples.Grover.Spec.L3.groverProb_eq_sq (by norm_num) 1,
      FormalRV.Examples.Grover.Spec.L3.groverAmp_two_one]
    norm_num
  rw [h1]
  exact fun hc => control_zero_trips_is_not_certainty hc.symm

#print axioms uniformBand_outer_eq_superOf
#print axioms hBandCom_on_zeros_superOf
#print axioms hBand_is_hBandCom
#print axioms grover_hBand_makes_uniform
#print axioms ks_unrollAsc
#print axioms ks_forRange_zero_lo
#print axioms iterate_l1Update_uniform
#print axioms grover_S_of_trip_body
#print axioms grover_S_of_tripBody
#print axioms control_trip_body_lowers
#print axioms control_one_trip_is_not_the_identity
#print axioms control_zero_trips_is_not_certainty
#print axioms control_one_trip_changes_the_value

end FormalRV.Examples.Grover.Init

#verify_clean FormalRV.Examples.Grover.Init.uniformBand_outer_eq_superOf
#verify_clean FormalRV.Examples.Grover.Init.hBandCom_on_zeros_superOf
#verify_clean FormalRV.Examples.Grover.Init.hBand_is_hBandCom
#verify_clean FormalRV.Examples.Grover.Init.grover_hBand_makes_uniform
#verify_clean FormalRV.Examples.Grover.Init.ks_unrollAsc
#verify_clean FormalRV.Examples.Grover.Init.ks_forRange_zero_lo
#verify_clean FormalRV.Examples.Grover.Init.iterate_l1Update_uniform
#verify_clean FormalRV.Examples.Grover.Init.grover_S_of_trip_body
-- the slot pin: the type of this one is the shipped `FormalRV.Examples.Grover.Spec.grover_S`.
#verify_clean FormalRV.Examples.Grover.Init.grover_S_of_tripBody
#verify_clean FormalRV.Examples.Grover.Init.control_trip_body_lowers
#verify_clean FormalRV.Examples.Grover.Init.control_one_trip_is_not_the_identity
#verify_clean FormalRV.Examples.Grover.Init.control_zero_trips_is_not_certainty
#verify_clean FormalRV.Examples.Grover.Init.control_one_trip_changes_the_value