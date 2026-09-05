/-
  FormalRV.Examples.Grover.Assembly — the `grover_S` assembly and its honest residual.

  ⚠ Produced in parallel with `FormalRV.Examples.Grover.Init.lean`, which reduces `grover_S` to a SINGLE hypothesis;
  this module's `grover_S_of_pieces` takes two.  Both are kept: they are independent reductions of
  the same obligation, and having two makes the residual checkable from either side.

  ⚠⚠ **THE READOUT CELL MIGRATED AND `gR` MOVED WITH IT.**  `Circ.toBaseCom` now honours
  `Circ.measure`'s RECORD index, so the program's own readout cell is
  `Circ.mzInto i r = measure i r ⨾ cif r (X i)` where it was
  `Circ.mzRecord i r = measure i i ⨾ cif i (CX i r ⨾ X i)` — the `CX` copy is gone.  `gR` (§1) is
  pinned to `groverProg` by `rfl`, so it is written at the new cell.  ⚠ NOTHING ELSE HERE MOVED:
  the fuel split is still 32 → 31/30/30, and `Read.grover_readsProb_of_premeasurement` is still
  applied at `g = 25` (its `g + 5` binder), so no claim in this file changed CONTENT.
-/

/-
  LANE: Grover — the `grover_S` assembly.
  ⚠ This block used to read "SCRATCH — `grover_S` ASSEMBLY.  Contains a deliberate SENTINEL that
  MUST error."  That claim is FALSE and is corrected rather than deleted: there is no sentinel in
  this file, the module compiles clean, and what states its standing is the five `#verify_clean`
  lines at the foot.
-/
import FormalRV.Examples.Grover.L2
import FormalRV.Examples.Grover.Read
import FormalRV.Verifier.ProofGate
open FormalRV.QParamSpec


namespace FormalRV.Examples.Grover.Spec.Assemble

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParam.Ex1 (bandAssign hBandCom uniformBand zeroKet toBaseCom_unrollAsc_H
  hBandCom_makes_uniform)
open FormalRV.QParamSpec.Programs (v gc n0 groverDiffusion)
open FormalRV.Examples.Grover.Spec
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1.  THE THREE SYNTACTIC BLOCKS, PINNED TO THE PROGRAM BY `rfl` -/

/-- The opening Hadamard band. -/
def gH : Circ := Circ.forRange "i" n0 (v "n") (Circ.H (v "i"))

/-- The `k`-loop: oracle ⨾ diffusion. -/
def gK : Circ := Circ.forRange "t" n0 (v "k")
  (gc "groverOracle" [v "n", v "s", v "anc"] ⨾ groverDiffusion)

/-- The record band.

    ⚠ **THE CELL MIGRATED — `Circ.mzRecord` → `Circ.mzInto`.**  The lowering now honours
    `Circ.measure`'s record index, so the program's own readout cell is
    `mzInto i r = measure i r ⨾ cif r (X i)` in place of
    `mzRecord i r = measure i i ⨾ cif i (CX i r ⨾ X i)`; the `CX` copy is gone.  This `def` is
    pinned to the program by `groverProg_split`'s `rfl`, so it had to move with it.

    ⚠⚠ **AND THE SLOT MOVED TO `(rec + n) + i` (2026-08-18).**  A program's surface slot `c[j]` is
    record wire `qubits + j` under the 0-based private-record convention, and `grover` declares
    `q: rec + n`.  `groverProg_split` is `rfl`, so this `def` cannot drift from the program
    silently — write the old base here and the module stops compiling, which is why the pin is
    kept in this shape rather than as a lookalike stated inline. -/
def gR : Circ := Circ.forRange "i" n0 (v "n")
  (Circ.mzInto (v "i") (GExpr.add (GExpr.add (v "rec") (v "n")) (v "i")))

/-- ★ NOT A SECOND PROGRAM: the three blocks ARE `groverProg`, by `rfl`. -/
theorem groverProg_split : groverProg = (gH ⨾ (gK ⨾ gR)) := rfl

/-- The fuel bookkeeping, spelled out: `groverFuel = 32`, `elab_seq` peels one per `⨾`. -/
theorem groverElab_split (env : VarEnv) :
    elabAt groverGenv [] 32 env groverProg
      = (elabAt groverGenv [] 31 env gH
          ⨾ (elabAt groverGenv [] 30 env gK ⨾ elabAt groverGenv [] 30 env gR)) := by
  rw [groverProg_split, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]

/-- The structural inverse of the `.seq` case of `Circ.toBaseCom`. -/
theorem seq_lower_inv (a b : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (C : BaseCom dim) (h : (a ⨾ b).toBaseCom aenv dim env off = some C) :
    ∃ x y : BaseCom dim, a.toBaseCom aenv dim env off = some x
      ∧ b.toBaseCom aenv dim env off = some y ∧ C = Com.useq x y := by
  have hun : (a ⨾ b).toBaseCom aenv dim env off
      = match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none := rfl
  rw [hun] at h
  cases ha : a.toBaseCom aenv dim env off with
  | none => rw [ha] at h; cases hb : b.toBaseCom aenv dim env off <;> rw [hb] at h <;> exact absurd h (by simp)
  | some x =>
      cases hb : b.toBaseCom aenv dim env off with
      | none => rw [ha, hb] at h; exact absurd h (by simp)
      | some y =>
          rw [ha, hb] at h
          exact ⟨x, y, rfl, rfl, (Option.some.inj h).symm⟩

/-! ## §2.  THE TWO STILL-MISSING PIECES, AS NAMED `Prop`s

Each is stated ON THE PROGRAM'S OWN SUB-BLOCK, at the fuel `groverFuel = 32` actually forces, and
each is quantified exactly as `grover_S` quantifies.  Nothing below weakens `grover_S`. -/

/-- ⛔ **OWED PIECE 1 — THE OPENING H-BAND MAKES THE UNIFORM BAND SUPERPOSITION.**

`|0…0⟩ ↦ superOf dim (range (2ⁿ)) (uniformAmp n) (bandAssign 0 n)`, on the LOWERING of the
program's own `for i in 0..<n do H(i)` at the fuel the top-level `⨾` leaves it (31).

This is the ONE place `pureOf` enters, and it is the shape L1/L2 consume: every wire outside
`[0,n)` — ancillas AND the whole record band — is `|0⟩`. -/
def HBandUniform : Prop :=
  ∀ (dim n k s anc rec : Nat), GroverW dim n k s anc rec →
    ∀ CH : BaseCom dim,
      (elabAt groverGenv [] 31 (groverEnv n k s anc rec) gH).toBaseCom [] dim
          (groverEnv n k s anc rec) 0 = some CH →
      c_eval CH (pureOf dim (fun _ => false))
        = superOf dim (Finset.range (2 ^ n)) (L2.uniformAmp n) (bandAssign 0 n)

/-! ### ✅ PIECE 1 IS **NOT** OWED — it is `Ex1_ParallelH` plus a three-lemma bridge.

`FormalRV/QParam/Ex1_ParallelH.lean` already proves the H-band's lowering (`toBaseCom_unrollAsc_H`)
and its action on `|0…0⟩⟨0…0|` (`hBandCom_makes_uniform`), ∀-parametrically.  What was missing is
only that Grover's band is written `H(i)`, not `H(base + i)`, and that the two files spell the
output state differently (`uniformBand * uniformBandᴴ` vs `superOf`). -/

/-- Grover's H-band elaborates to `Ex1_ParallelH`'s `unrollAsc` shape at base `0`. -/
theorem elab_gH (aenv : ArrEnv) (f : Nat) (env : VarEnv) (n : Nat)
    (hn : (v "n").eval env aenv = n) :
    elabAt groverGenv aenv (f + 2) env gH
      = unrollAsc (fun k => Circ.H (.lit (0 + k))) n := by
  rw [gH, FormalRV.QParam.elab_forRange, show (v "n").eval env aenv = n from hn]
  rfl

/-- …and therefore lowers to `Ex1_ParallelH`'s `hBandCom dim 0 n`. -/
theorem gH_lowers (aenv : ArrEnv) (f dim : Nat) (env envL : VarEnv) (n : Nat)
    (hn : (v "n").eval env aenv = n) :
    (elabAt groverGenv aenv (f + 2) env gH).toBaseCom aenv dim envL 0
      = some (hBandCom dim 0 n) := by
  rw [elab_gH aenv f env n hn, toBaseCom_unrollAsc_H aenv dim 0 envL 0 n]

/-- `pureOf` and `Ex1_ParallelH`'s `zeroKet` outer product are the SAME term. -/
theorem pureOf_false (dim : Nat) :
    pureOf dim (fun _ => false) = zeroKet dim * (zeroKet dim)ᴴ := rfl

/-- `uniformBand` is the ket whose `superOf` amplitude vector is `L2.uniformAmp`. -/
theorem uniformBand_eq_ket (dim n : Nat) :
    uniformBand dim 0 n
      = ∑ x ∈ Finset.range (2 ^ n), L2.uniformAmp n x • f_to_vec dim (bandAssign 0 n x) := by
  rw [uniformBand, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1
  simp [L2.uniformAmp]

/-- The two spellings of the post-H state agree. -/
theorem uniformBand_outer (dim n : Nat) :
    uniformBand dim 0 n * (uniformBand dim 0 n)ᴴ
      = superOf dim (Finset.range (2 ^ n)) (L2.uniformAmp n) (bandAssign 0 n) := by
  rw [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket, uniformBand_eq_ket]

/-- ✅ **PIECE 1, DISCHARGED.** -/
theorem hBandUniform_holds : HBandUniform := by
  intro dim n k s anc rec hw CH hCH
  have hlow := gH_lowers [] 29 dim (groverEnv n k s anc rec) (groverEnv n k s anc rec) n rfl
  have hEq : CH = hBandCom dim 0 n := Option.some.inj (hCH.symm.trans hlow)
  subst hEq
  have hfit : 0 + n ≤ dim := by
    have := hw.hanc; have := hw.hrec; have := hw.hdim; omega
  rw [pureOf_false, hBandCom_makes_uniform dim 0 n hfit, uniformBand_outer]

#print axioms hBandUniform_holds

/-- ⛔ **OWED PIECE 2 — THE `k`-LOOP IS `k`-FOLD CONJUGATION BY ONE `L1Step` MATRIX.**

Two things at once, and they are the two structurally hard ones:

  * the `forRange "t"` lowering is the `k`-fold COMPOSITE of one body (loop unrolling), and
  * one body — `groverOracle ⨾ groverDiffusion` — acts on band superpositions as conjugation by a
    single matrix `G` meeting `L2.L1Step G 0 n s`, i.e. L1's amplitude update.

⚠ The `∃ G` is OUTSIDE the `∀ α`: the same `G` at every step, which is what makes iteration legal
(the same lift `L2.mcz_l1Step` performs for the `mcz` gadget). -/
def LoopIsIterate : Prop :=
  ∀ (dim n k s anc rec : Nat), GroverW dim n k s anc rec →
    ∀ CK : BaseCom dim,
      (elabAt groverGenv [] 30 (groverEnv n k s anc rec) gK).toBaseCom [] dim
          (groverEnv n k s anc rec) 0 = some CK →
      ∃ G : Square dim, L2.L1Step G 0 n s ∧
        ∀ α : Nat → ℂ,
          c_eval CK (superOf dim (Finset.range (2 ^ n)) α (bandAssign 0 n))
            = (L2.conjBy G)^[k] (superOf dim (Finset.range (2 ^ n)) α (bandAssign 0 n))

/-! ## §3.  THE ASSEMBLY -/

/-- ★★★★★★ **`grover_S` FROM THE TWO OWED PIECES.**

Everything else is LANDED and used directly:

  * `L2.from_uniform_of_l1Step` (which is `L2.iterate_of_l1Step` ∘ `L2.l1Step_twoValR`, and via
    `L2.l1Update_twoValR` rests on `GroverBandSpan.bandSpan_holds` — the unconditional L1),
  * `L2.marked_amp_eq`,
  * `L3.groverProb_eq_sq` (the closed form),
  * `Read.grover_readsProb_of_premeasurement` (the Born read-off through the program's own
    record band).

The band-layout side conditions are DISCHARGED from `GroverW`, not assumed: `rec + n + n ≤ dim`
is `GroverW.hdim` verbatim, and `s < 2^n` is `GroverW.hs`.

⚠ The separation `n ≤ rec` used to be derived here from `hanc`/`hrec` and handed to the read
lemma.  It is gone: the record band now sits at `rec + n`, so the separation the lemma actually
needs is `n ≤ rec + n`, which holds for every `rec`.  Deriving it would have been ceremony around
a hypothesis no instantiation could fail. -/
theorem grover_S_of_pieces (h1 : HBandUniform) (h2 : LoopIsIterate) : grover_S := by
  intro dim env _hW C hC n k s anc rec henv hw
  subst henv
  -- fuel is the constant 32, and the top-level `⨾`s split it 31 / 30 / 30
  rw [show groverFuel (groverEnv n k s anc rec) = 32 from rfl, groverElab_split] at hC
  obtain ⟨CH, CKR, hCH, hCKR, rfl⟩ := seq_lower_inv _ _ _ _ _ _ _ hC
  obtain ⟨CK, CR, hCK, hCR, rfl⟩ := seq_lower_inv _ _ _ _ _ _ _ hCKR
  -- the band-layout facts
  have hfit : rec + n + n ≤ dim := hw.hdim
  have hs : s < 2 ^ n := hw.hs
  -- the two owed pieces
  obtain ⟨G, hG, hiter⟩ := h2 dim n k s anc rec hw CK hCK
  have hH := h1 dim n k s anc rec hw CH hCH
  -- the state after the H band and the k-loop
  simp only [FormalRV.Framework.BaseCom.c_eval_useq]
  rw [hH, hiter (L2.uniformAmp n), L2.from_uniform_of_l1Step hs hG k]
  -- the Born read-off through the program's own record band
  rw [Read.grover_readsProb_of_premeasurement dim n k s anc rec 25 hfit hs
      (L2.twoValR s (L3.groverAmp n k)) CR hCR,
    L2.marked_amp_eq n s k,
    show star ((((L3.groverAmp n k).1 : ℝ) : ℂ)) = (((L3.groverAmp n k).1 : ℝ) : ℂ) from
      Complex.conj_ofReal _,
    ← Complex.ofReal_mul, L3.groverProb_eq_sq hw.hn k, sq]

#print axioms grover_S_of_pieces

/-- ★★★★★★★ **THE HONEST RESIDUAL, IN ONE HYPOTHESIS.**  Piece 1 is discharged above, so
`grover_S` now rests on `LoopIsIterate` ALONE. -/
theorem grover_S_of_loop (h2 : LoopIsIterate) : grover_S :=
  grover_S_of_pieces hBandUniform_holds h2

#print axioms grover_S_of_loop

/-! ## §4.  THE OWED PIECES ARE NOT VACUOUS — piece 2's `∃ G` interface IS met by the real gadget

`L2.mcz_l1Step` produces exactly an `L1Step G 0 n s` from the `mcz` gadget's OWN lowering, at every
`n ≥ 2`.  So the only thing `LoopIsIterate` adds beyond what is already proved is
(i) the loop unrolling and (ii) the identification of `groverOracle ⨾ groverDiffusion`'s lowering
with the `mczG` sandwich.

⚠ AND IT EXPOSES A REAL HYPOTHESIS GAP: `mcz_l1Step` needs `base + anc + n < dim` STRICTLY, while
`GroverW` gives only `anc + (n−2) + n ≤ dim`.  At `n = 2` those differ (`anc + 2 ≤ dim` vs
`anc + 2 < dim`), so the `mcz` inhabitant does NOT cover the whole of `GroverW` as stated. -/
theorem loopIsIterate_interface_is_inhabited (dim n s anc : Nat)
    (h2 : 2 ≤ n) (hna : n ≤ anc) (hdim : anc + n < dim) (hs : s < 2 ^ n) :
    ∃ G : Square dim, L2.L1Step G 0 n s := by
  obtain ⟨M, U, _, _, hstep⟩ :=
    L2.mcz_l1Step (dim := dim) [] (groverEnv n 0 s anc 0) (groverEnv n 0 s anc 0) 0 0
      (GExpr.var "n") (GExpr.var "anc") s
      (by simpa [groverEnv] using h2) (by simpa [groverEnv] using hna)
      (by simpa [groverEnv] using hdim) (by simpa [groverEnv] using hs)
  exact ⟨_, by simpa [groverEnv] using hstep⟩

#print axioms loopIsIterate_interface_is_inhabited

/-- ⚠ **`LoopIsIterate` IS NOT VACUOUSLY TRUE.**  Its `∀ CK, lowering = some CK → …` premise is
SATISFIED at every `W`-admitted point: `grover_W_holds` says the WHOLE program lowers, and
`seq_lower_inv` splits that into the three blocks.  So a lane cannot "close" `grover_S` by
arranging for `gK` not to lower. -/
theorem loop_lowers_at_every_W (dim n k s anc rec : Nat) (hw : GroverW dim n k s anc rec) :
    ∃ CK : BaseCom dim,
      (elabAt groverGenv [] 30 (groverEnv n k s anc rec) gK).toBaseCom [] dim
        (groverEnv n k s anc rec) 0 = some CK := by
  obtain ⟨⟨C, hC, _⟩, _⟩ :=
    grover_W_holds dim (groverEnv n k s anc rec) ⟨n, k, s, anc, rec, rfl, hw⟩
  rw [show groverFuel (groverEnv n k s anc rec) = 32 from rfl, groverElab_split] at hC
  obtain ⟨_, CKR, _, hCKR, _⟩ := seq_lower_inv _ _ _ _ _ _ _ hC
  obtain ⟨CK, _, hCK, _, _⟩ := seq_lower_inv _ _ _ _ _ _ _ hCKR
  exact ⟨CK, hCK⟩

#print axioms loop_lowers_at_every_W

#verify_clean FormalRV.Examples.Grover.Spec.Assemble.hBandUniform_holds
#verify_clean FormalRV.Examples.Grover.Spec.Assemble.grover_S_of_pieces
#verify_clean FormalRV.Examples.Grover.Spec.Assemble.grover_S_of_loop
#verify_clean FormalRV.Examples.Grover.Spec.Assemble.loopIsIterate_interface_is_inhabited
#verify_clean FormalRV.Examples.Grover.Spec.Assemble.loop_lowers_at_every_W

end FormalRV.Examples.Grover.Spec.Assemble
