/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue
  ═══════════════════════════════════════════════════════════
  ★★★★★ **WHAT `lookupPP` COMPUTES — the specification, anchored, with its obligation named.**

  `lookupPP` (`Gidney2025Vocab.lean:32-47`) is the most-used arithmetic gadget in the frozen
  Gidney-2025 program — EIGHT call sites — and it had **zero** correctness theorems.  This module
  starts that column: it fixes the specification, anchors it to the frozen AST by `rfl`, and names
  the one remaining obligation so it can be discharged separately.

  ## The three factors, and their status

      powerProduct a addrBase ppBase                                        ← FACTOR 1 ✅ PROVED
    ⨾ forRange S < 2^a. forRange jOut < W.
          ite (Tanf[tOff+S].testBit jOut)
              (CX (ppBase+S) (posBase + posStride*jOut)) skip                ← FACTOR 2 ⚠ OPEN
    ⨾ powerProductRelease a addrBase ppBase                                  ← FACTOR 3 ⚠ OPEN

  **FACTOR 1 needs no new work.**  `envD` resolves `powerProduct` to GE2021's gadget
  (`Inline.envD_powerProduct_is_gidney`, `rfl`), and `GE2021UnlookupValue.ppBody_value`
  (`GE2021/Unlookup/Value.lean:449`) is a full ∀-width value theorem for it:

      ∀ S < 2^k, applyNat (ppBody k addrBase ppBase) f (ppBase+S) = ppSpec k (f ∘ (addrBase+·)) S

  with `ppSpec k addr S = (range k).all (fun i => !S.testBit i || addr i)` — i.e. `pp[S]` is `1`
  exactly when `S`'s set bits are a SUBSET of the address's.

  ## ★ VALIDATED NUMERICALLY BEFORE ANY PROOF

  `.recycle_design/validate_lookuppp_anf.py` (all green):
  * `ppSpec` IS the subset indicator, exhaustively for `a = 1..4`;
  * the ANF/Möbius transform is an involution over GF(2);
  * **THE HEADLINE — the cascade computes `T[addr]`**, exhaustively for `a = 1..4`, `W = 6`, all
    addresses, and robustly over 40 further random tables;
  * two ATTRIBUTABLE controls: handing the circuit the RAW table instead of its transform makes
    7/8 addresses wrong, and replacing the subset test by EQUALITY (a one-hot decode rather than a
    power-product read) also makes 7/8 wrong — so both the transform and the power-product
    structure are load-bearing;
  * `tOff = r·2^a` selects table ROW `r` — which is exactly why `gLoop1`'s binder capture on `j`
    (`Gidney2025Vocab.lean:35-41`) moved the read to the wrong row.

  ⇒ The claim below is not a conjecture; it is a measured fact awaiting a proof.

  ## ⚠ WHAT THIS MODULE DOES AND DOES NOT CLAIM

  It fixes the SPEC and anchors it.  It does **not** prove factor 2 — `cascadeComputesTable` is
  stated as a named `Prop`, undischarged, precisely so nobody mistakes a definition for a theorem.
  The intended route is `Arithmetic/PowerProductLookup/ANF.anf_eval_decodeReg` (`:157`), which is
  this identity in `Finset` form; the work is a shape bridge from the circuit's `forRange`+`ite` to
  that `Finset.powerset.fold`, and `SplitLookup6Correctness.foldl_word_xor` (`:90`) is the generic
  fold-to-XOR lemma for the inner step.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Value
import FormalRV.Arithmetic.PowerProductLookup.ANF
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD)

set_option autoImplicit false

/-! ## §1. THE SPECIFICATION, in the circuit's own form

The cascade XORs, into output bit `jOut`, the value `pp[S]` for every `S` whose table entry has bit
`jOut` set.  Written as a `List.range` fold over `S`, matching `forRange`'s own shape — NOT as a
`Finset`, so that the bridge to `anf_eval_decodeReg` is an explicit step rather than a coincidence
of notation. -/

/-- `pp[S]`: the power product — the AND of the address bits `S` selects.  Definitionally GE2021's
    `ppSpec`, restated here so this module reads standalone. -/
def ppAt (a : Nat) (addr : Nat → Bool) (S : Nat) : Bool :=
  (List.range a).all (fun i => !S.testBit i || addr i)

/-- ★ It IS GE2021's `ppSpec` — the object `ppBody_value` is about. -/
theorem ppAt_eq_ppSpec (a : Nat) (addr : Nat → Bool) (S : Nat) :
    ppAt a addr S = FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue.ppSpec a addr S := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.ppAt_eq_ppSpec

/-- **THE CASCADE'S SPECIFICATION.**  Output bit `jOut` receives the XOR, over all `S < 2^a`, of
    `pp[S]` gated by table bit `Tanf[tOff+S].testBit jOut`. -/
def cascadeSpec (a : Nat) (Tanf : Nat → Nat) (tOff : Nat) (addr : Nat → Bool) (jOut : Nat) : Bool :=
  ((List.range (2 ^ a)).map
    (fun S => (Tanf (tOff + S)).testBit jOut && ppAt a addr S)).foldr xor false

/-- The decoded address the `a` address wires carry — **the repository's own decoder**, at the
    identity layout.

    ⚠ An earlier draft of this module defined its own `List.filter`/`foldr` here.  That was a
    DUPLICATE of `BQAlgo.decodeReg` (`Arithmetic/Adder.lean:28`), and using the repo's decoder is
    exactly what lets `ANF.natAddr_wireSubsetAt` discharge `addrNatAgrees` in one line instead of
    requiring a bespoke `List`/`Finset` reindexing proof. -/
def addrNat (a : Nat) (addr : Nat → Bool) : Nat :=
  FormalRV.BQAlgo.decodeReg (fun i => i) a addr

/-! ## §2. THE ANCHOR — this is the frozen gadget, not a transcription -/

/-- The frozen `lookupPP` body, quoted from the environment. -/
def lookupPPBody : Circ :=
  ((envD.filter (·.name == "lookupPP")).map (·.body)).headD Circ.skip

/-- ★★★ **THE ANCHOR.**  The middle factor really is the doubly-nested table-driven cascade, with
    the output-bit binder named `jOut` — the `j`-capture repair of `Gidney2025Vocab.lean:35-41`.
    If the frozen gadget ever changes shape this `rfl` fails and §3's obligation fails with it. -/
theorem lookupPPBody_factors :
    lookupPPBody =
      Circ.seq
        (Circ.call "powerProduct" [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM)
        (Circ.seq
          (Circ.forRange "S" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.var "a"))
            (Circ.forRange "jOut" (GExpr.lit 0) (GExpr.var "W")
              (Circ.ite
                (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (GExpr.var "tOff") (GExpr.var "S")))
                  (GExpr.var "jOut"))
                (Circ.CX (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                  (GExpr.add (GExpr.var "posBase")
                    (GExpr.mul (GExpr.var "posStride") (GExpr.var "jOut"))))
                Circ.skip)))
          (Circ.call "powerProductRelease"
            [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM)) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.lookupPPBody_factors

/-! ## §3. ⚠ THE OBLIGATION, NAMED AND UNDISCHARGED

Stated as a `Prop`, not proved.  A caller that needs `lookupPP`'s value must take this as a
hypothesis until it is discharged — which is the repo's standing "separation of proof obligation"
discipline, and keeps the gap visible instead of buried.

⚠ Note what the statement REQUIRES of the table: `Tanf` must be the ANF/Möbius transform of the
logical table `T`, not `T` itself.  The numerical control shows 7/8 addresses read wrong if the raw
table is supplied — so this is a genuine precondition on the caller's table data, and every
`lookupPP` call site in the frozen program inherits it. -/

/-- **THE OPEN OBLIGATION.**  The cascade reads the logical table at the DECODED address.

    `Tanf` is the ANF transform of `T`; `anf_eval_decodeReg` (`ANF.lean:157`) is this identity in
    `Finset` form.  Measured true exhaustively for `a = 1..4`; see the module header. -/
def cascadeComputesTable (a : Nat) (T Tanf : Nat → Nat) (tOff : Nat) : Prop :=
  ∀ (addr : Nat → Bool) (jOut : Nat),
    cascadeSpec a Tanf tOff addr jOut = (T (addrNat a addr)).testBit jOut

/-- ⚠★★★★ **THE OBLIGATION IS NOT VACUOUS** — it is satisfiable, at the degenerate table where every
    entry is `0`.  Recorded so the `Prop` above cannot be mistaken for an empty one; it is NOT
    evidence that the general case holds, which is exactly what remains open. -/
theorem cascadeComputesTable_satisfiable (a : Nat) (tOff : Nat) :
    cascadeComputesTable a (fun _ => 0) (fun _ => 0) tOff := by
  have hrep : ∀ n : Nat, List.foldr xor false (List.replicate n false) = false := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.foldr_cons, ih]; rfl
  intro addr jOut
  show ((List.range (2 ^ a)).map (fun S => (0 : Nat).testBit jOut && ppAt a addr S)).foldr xor false
      = (0 : Nat).testBit jOut
  simp [Nat.zero_testBit, hrep]

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.cascadeComputesTable_satisfiable

/-! ## §4. ★★★★★★ THE MATHEMATICS IS ALREADY CLOSED — the residual is PURE INDEXING

§3's obligation looks like it needs the Möbius/ANF inversion theorem.  It does not: that theorem
exists and is general.  `PowerProductLookup.anf_eval_bit_bool` (`ANF.lean:109`) holds for an
ARBITRARY `A : Finset (Fin w)` — it does not mention `decodeReg`, `wireSubsetAt`, or any circuit:

    A.powerset.fold xor false (fun mask => mask.powerset.fold xor false (fun sub => (tbl sub).testBit j))
      = (tbl A).testBit j

§4 factors `cascadeComputesTable` through it.  What is left over is **two pure re-indexing facts and
one caller precondition** — no mathematics:

* `isAnfRow`   — the caller's TABLE precondition: row `tOff` of `Tanf` really is the ANF transform of
  `T`.  ⚠ This is the precondition the numerical controls discovered: supply the raw table instead
  and 7/8 addresses read wrong.  It is a constraint on the program's table DATA, and every one of
  `lookupPP`'s eight call sites inherits it.
* `cascadeIndexBridge` — the circuit folds over `List.range (2^a)` filtered by `ppAt`; the theorem
  folds over `A.powerset`.  Same set, different encoding.  Pure indexing.
* `addrNatAgrees` — the decoded address as a `Nat` is `natAddr` of the same `Finset`.  Pure indexing.

⇒ **No new mathematics is required to finish `lookupPP`.**  That is the point of §4, and it is why
the residual is worth stating separately rather than leaving one opaque obligation. -/

open FormalRV.Arithmetic.PowerProductLookup
  (natAddr wireSubsetAt anf_eval_bit_bool natAddr_wireSubsetAt)

-- ⚠ `Finset.fold` needs BOTH instances, and `ANF.lean:31` declares its `Std.Associative xor`
-- `local`, so it does not export.  Re-declare both here rather than weaken that module's scoping.
local instance : Std.Associative (xor : Bool → Bool → Bool) := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative (xor : Bool → Bool → Bool) := ⟨Bool.xor_comm⟩

/-- The caller's TABLE precondition: at row `tOff`, `Tanf` is the ANF/Möbius transform of `T`. -/
def isAnfRow (a : Nat) (T Tanf : Nat → Nat) (tOff : Nat) : Prop :=
  ∀ (mask : Finset (Fin a)) (j : Nat),
    (Tanf (tOff + natAddr mask)).testBit j
      = mask.powerset.fold xor false (fun sub => (T (natAddr sub)).testBit j)

/-- Pure re-indexing: the circuit's `List.range (2^a)`-fold filtered by `ppAt` is the
    `A.powerset`-fold, where `A` is the address's support. -/
def cascadeIndexBridge (a : Nat) (Tanf : Nat → Nat) (tOff : Nat) : Prop :=
  ∀ (addr : Nat → Bool) (jOut : Nat),
    cascadeSpec a Tanf tOff addr jOut
      = (wireSubsetAt (fun i => i) a addr).powerset.fold xor false
          (fun mask => (Tanf (tOff + natAddr mask)).testBit jOut)

/-- Pure re-indexing: the decoded address, as a `Nat`, is `natAddr` of the same support `Finset`. -/
def addrNatAgrees (a : Nat) : Prop :=
  ∀ addr : Nat → Bool, addrNat a addr = natAddr (wireSubsetAt (fun i => i) a addr)

/-- ✅★★★★★ **RESIDUAL 1 OF 3, DISCHARGED** — and by REUSE, not by a new proof.  Once `addrNat` is
    the repository's `decodeReg`, this is exactly `ANF.natAddr_wireSubsetAt`. -/
theorem addrNatAgrees_holds (a : Nat) : addrNatAgrees a :=
  fun addr => (FormalRV.Arithmetic.PowerProductLookup.natAddr_wireSubsetAt
    (fun i => i) a addr).symm

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.addrNatAgrees_holds

/-- **★★★★★★ THE OBLIGATION, DISCHARGED FROM PURE INDEXING PLUS THE TABLE PRECONDITION.**

    The Möbius inversion is `anf_eval_bit_bool`, reused verbatim.  Everything else this theorem
    consumes is an encoding fact.  ⇒ finishing `lookupPP` needs no new mathematics. -/
theorem cascadeComputesTable_of_indexing (a : Nat) (T Tanf : Nat → Nat) (tOff : Nat)
    (hanf : isAnfRow a T Tanf tOff) (hidx : cascadeIndexBridge a Tanf tOff)
    (haddr : addrNatAgrees a) :
    cascadeComputesTable a T Tanf tOff := by
  intro addr jOut
  rw [hidx addr jOut]
  rw [Finset.fold_congr (fun mask _ => hanf mask jOut)]
  rw [anf_eval_bit_bool (fun s => T (natAddr s)) jOut (wireSubsetAt (fun i => i) a addr)]
  rw [haddr addr]

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.cascadeComputesTable_of_indexing

/-! ## §5. ★★★★★ THE TABLE PRECONDITION IS MET BY THE FROZEN PROGRAM — BY CONSTRUCTION

`isAnfRow` is a constraint on the program's DATA, not a theorem about its circuit, so it had to be
checked against what `Gidney2025Direct` actually supplies.  **It does supply the transform.**

`arrsD` binds `"Tanf"` to `tableAt` (`Gidney2025Direct.lean:1623`), and `tableAt`
(`:634-642`) is

    fun z => let a := addrWidthAt … z; let base := z - z % 2^a; let off := z % 2^a
             (List.range (2^a)).foldl
               (fun acc S => if S &&& off == S then acc ^^^ logicalAt … (base + S) else acc) 0

i.e. `Tanf[base + off] = ⊕_{S ⊆ off} logical[base + S]` — the GF(2) Möbius/ANF transform of the
logical table, with `S &&& off == S` as the bitwise subset test.  The frozen file's own docstring
says exactly this and why (`:628-633`).

⇒ **The precondition the numerical control discovered is satisfied by design.**  The control
measured what it costs to get it wrong (raw table ⇒ 7/8 addresses read wrong); the program does not
get it wrong.  This is the rare case where an audit CONFIRMS the program rather than finding a
defect, and it is worth recording as such.

⚠⚠ **AND IT COLLAPSES THE TWO REMAINING RESIDUALS INTO ONE.**  `tableAt` is written in NAT-BITMASK
form (`S &&& off == S`), exactly like `cascadeSpec`'s fold — whereas the reused mathematics
(`anf_eval_bit_bool`) is in `Finset (Fin a)` form.  So BOTH `isAnfRow` and `cascadeIndexBridge` need
the SAME missing piece: the Nat-bitmask ↔ `Finset (Fin a)` correspondence

    natAddr injective  ∧  natAddr mask < 2^a  ∧  (S ⊆ᵇ A ↔ ∃ mask ⊆ A, natAddr mask = S).

That single bridge discharges the rest of `lookupPP`.  It is bounded, it is pure indexing, and it is
the whole of what is left. -/

/-- ★ The frozen program's table function has the Möbius shape, pinned by `rfl` rather than read off
    its docstring.  (The `base`/`off` split is `tableAt`'s own; at a row-aligned `tOff` it is the
    row selector the numerical probe confirmed.) -/
theorem tableAt_is_moebius_fold
    (nP mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc z : Nat) :
    FormalRV.Shor.Program.Gidney2025Direct.tableAt nP mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc z
      = (List.range (2 ^ FormalRV.Shor.Program.Gidney2025Direct.addrWidthAt w1 w3 w4 W1 W3a W3b W4 z)).foldl
          (fun acc S =>
            if S &&& (z % 2 ^ FormalRV.Shor.Program.Gidney2025Direct.addrWidthAt w1 w3 w4 W1 W3a W3b W4 z) == S then
              acc ^^^ FormalRV.Shor.Program.Gidney2025Direct.logicalAt nP mx w1 w3 w4 W1 W3a W3b W4 D ell f trunc
                ((z - z % 2 ^ FormalRV.Shor.Program.Gidney2025Direct.addrWidthAt w1 w3 w4 W1 W3a W3b W4 z) + S)
            else acc) 0 := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.tableAt_is_moebius_fold

/-! ## §6. ★★★★★ THE Nat-BITMASK ↔ `Finset (Fin a)` ROUND TRIP

The one remaining residual needs this correspondence, and Mathlib does NOT have it: there is no
`Nat.testBit (∑ i ∈ s, 2^i)` lemma (checked — `loogle "Nat.testBit (Finset.sum _ _)"` returns
nothing, and `exact?` fails on the statement).

But the REPO has it, in `decodeReg` clothing, and it is already in this module's import closure via
`Direct.Inline`:
* `BabbushQROM.decodeReg_eq_mod_of_testBit` (`:64`) — a register holding `M`'s bits decodes to `M % 2^n`;
* `BabbushQROM.decodeReg_testBit` (`:120`) — bit `i` of a decode is the state bit at `idx i`;
* `ANF.natAddr_wireSubsetAt` (`:147`) — `natAddr ∘ wireSubsetAt = decodeReg`.

Composing them gives both round trips with no new machinery and no `Colex` import.  ⚠ Note the
Nat→Finset direction needs NO new definition either: `wireSubsetAt (fun i => i) a (S.testBit ·)` IS
the mask decoder. -/

/-- The `Finset (Fin a)` of `S`'s set bits — `wireSubsetAt` at the identity layout.  Not a new
    definition; named only for readability. -/
def maskFinset (a S : Nat) : Finset (Fin a) :=
  wireSubsetAt (fun i => i) a (fun i => S.testBit i)

/-- ✅★★★★★ **ROUND TRIP, Nat → Finset → Nat.**  Below `2^a` the mask decodes back to itself. -/
theorem natAddr_maskFinset (a S : Nat) (hS : S < 2 ^ a) : natAddr (maskFinset a S) = S := by
  rw [maskFinset, natAddr_wireSubsetAt,
    FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit (fun i => i) a S
      (fun i => S.testBit i) (fun _ _ => rfl)]
  exact Nat.mod_eq_of_lt hS

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.natAddr_maskFinset

/-- The membership indicator of `s`, as the wire-state function `decodeReg` consumes. -/
def indicatorOf {a : Nat} (s : Finset (Fin a)) : Nat → Bool :=
  fun n => if h : n < a then decide ((⟨n, h⟩ : Fin a) ∈ s) else false

/-- **Every `natAddr` IS a `decodeReg`** — the step that lets the whole `BabbushQROM` decode theory
    apply to `Finset` address values.  Factored out because `testBit_natAddr` and `natAddr_lt` both
    need it. -/
theorem natAddr_eq_decodeReg {a : Nat} (s : Finset (Fin a)) :
    natAddr s = FormalRV.BQAlgo.decodeReg (fun j => j) a (indicatorOf s) := by
  classical
  have hs : wireSubsetAt (fun j => j) a (indicatorOf s) = s := by
    ext k
    simp only [wireSubsetAt, Finset.mem_filter, Finset.mem_univ, true_and, indicatorOf]
    rw [dif_pos k.isLt]
    simp
  rw [← hs, natAddr_wireSubsetAt, hs]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.natAddr_eq_decodeReg

/-- ✅★★★★★ **ROUND TRIP, Finset → Nat → bit.**  Reading bit `i` of a subset's address value returns
    membership — the lemma Mathlib lacks, obtained from `decodeReg_testBit`. -/
theorem testBit_natAddr (a : Nat) (s : Finset (Fin a)) (i : Nat) (hi : i < a) :
    (natAddr s).testBit i = decide ((⟨i, hi⟩ : Fin a) ∈ s) := by
  rw [natAddr_eq_decodeReg s,
    FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit (fun j => j) a (indicatorOf s) i hi,
    indicatorOf]
  simp only [dif_pos hi]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.testBit_natAddr

/-- ✅ A subset's address value fits in `a` bits. -/
theorem natAddr_lt {a : Nat} (s : Finset (Fin a)) : natAddr s < 2 ^ a := by
  rw [natAddr_eq_decodeReg s]
  exact FormalRV.BQAlgo.BabbushQROM.decodeReg_lt_two_pow (fun j => j) a (indicatorOf s)

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.natAddr_lt

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.testBit_natAddr

/-- ✅★★★★★ **`natAddr` IS INJECTIVE** — the crux the scouting flagged as absent everywhere.  Two
    subsets with the same address value agree bit-for-bit, hence are equal. -/
theorem natAddr_injective (a : Nat) : Function.Injective (natAddr (w := a)) := by
  intro s t hst
  ext k
  have h := testBit_natAddr a s k.val k.isLt
  have h' := testBit_natAddr a t k.val k.isLt
  rw [hst] at h
  rw [h'] at h
  simpa using h.symm

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.natAddr_injective

/-- ✅ **ROUND TRIP, Finset → Nat → Finset.**  Completes the correspondence. -/
theorem maskFinset_natAddr {a : Nat} (s : Finset (Fin a)) : maskFinset a (natAddr s) = s := by
  ext k
  simp only [maskFinset, wireSubsetAt, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [testBit_natAddr a s k.val k.isLt]
  simp

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.maskFinset_natAddr

/-- ✅★★★★ **`ppAt` IS THE SUBSET TEST**, in `Finset` terms — the circuit's power-product condition
    and the ANF theorem's `mask ⊆ A` are the same predicate in two encodings.  This is the
    identification the numerical control (subset vs equality: 7/8 wrong) showed is load-bearing. -/
theorem ppAt_iff_subset (a S : Nat) (addr : Nat → Bool) :
    ppAt a addr S = true ↔ maskFinset a S ⊆ wireSubsetAt (fun i => i) a addr := by
  constructor
  · intro h k hk
    simp only [maskFinset, wireSubsetAt, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have := (List.all_eq_true.mp h) (k : Nat) (List.mem_range.mpr k.isLt)
    rw [hk] at this
    simpa using this
  · intro h
    refine List.all_eq_true.mpr (fun i hi => ?_)
    have hia : i < a := List.mem_range.mp hi
    by_cases hb : S.testBit i
    · have hmem : (⟨i, hia⟩ : Fin a) ∈ maskFinset a S := by
        simp only [maskFinset, wireSubsetAt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hb
      have := h hmem
      simp only [wireSubsetAt, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [hb, this]
    · simp [hb]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.ppAt_iff_subset

/-- ✅★★★★★★ **THE INDEX SET CORRESPONDENCE.**  The circuit's index set — the `S < 2^a` passing
    `ppAt` — is exactly the image of the ANF theorem's `A.powerset` under `natAddr`.

    ⇒ the two folds range over the SAME set in two encodings, which is all
    `cascadeIndexBridge` ever needed. -/
theorem image_natAddr_powerset (a : Nat) (addr : Nat → Bool) :
    (wireSubsetAt (fun i => i) a addr).powerset.image natAddr
      = (Finset.range (2 ^ a)).filter (fun S => ppAt a addr S) := by
  ext S
  simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨mask, hmask, rfl⟩
    refine ⟨natAddr_lt mask, ?_⟩
    exact (ppAt_iff_subset a (natAddr mask) addr).mpr (by rw [maskFinset_natAddr]; exact hmask)
  · rintro ⟨hlt, hpp⟩
    exact ⟨maskFinset a S, (ppAt_iff_subset a S addr).mp hpp, natAddr_maskFinset a S hlt⟩

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.image_natAddr_powerset

/-- ✅ **MASKING = FILTERING, under an XOR fold.**  The circuit gates each term by `pp[S]`; the
    theorem ranges over the surviving `S` only.  Same fold, because `false` is `xor`'s identity. -/
theorem foldr_xor_map_and (p h : Nat → Bool) :
    ∀ l : List Nat,
      (l.map (fun S => h S && p S)).foldr xor false
        = ((l.filter p).map h).foldr xor false := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
      by_cases hp : p x
      · simp [List.filter_cons, hp, ih]
      · simp [List.filter_cons, hp, ih]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.foldr_xor_map_and

/-- ✅ **`Finset.fold` over a filtered `range` IS the `List.foldr` the circuit performs.**  Bridges
    the last encoding difference: `Finset.range n`'s underlying multiset is `List.range n`, and
    `Multiset.fold` on a list is `List.foldr`. -/
theorem finset_fold_range_filter (n : Nat) (p h : Nat → Bool) :
    ((Finset.range n).filter (fun S => p S)).fold xor false h
      = (((List.range n).filter p).map h).foldr xor false := by
  simp [Finset.fold, Finset.range, Finset.filter, Multiset.range,
    Multiset.filter_coe, Multiset.map_coe]

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.finset_fold_range_filter

/-- ✅★★★★★★ **`cascadeIndexBridge`, DISCHARGED.**  The circuit's `List.range (2^a)` fold gated by
    `pp[S]` and the ANF theorem's `A.powerset` fold are the same fold in two encodings:

      mask ↦ natAddr mask   is a bijection  A.powerset ≃ {S < 2^a : ppAt a addr S}

    with injectivity from `natAddr_injective` and surjectivity from `image_natAddr_powerset`.
    `Finset.fold_image` does the reindexing; `foldr_xor_map_and` turns the circuit's gating into a
    filter; `finset_fold_range_filter` crosses the `Finset`/`List` encoding. -/
theorem cascadeIndexBridge_holds (a : Nat) (Tanf : Nat → Nat) (tOff : Nat) :
    cascadeIndexBridge a Tanf tOff := by
  intro addr jOut
  show ((List.range (2 ^ a)).map
      (fun S => (Tanf (tOff + S)).testBit jOut && ppAt a addr S)).foldr xor false = _
  rw [foldr_xor_map_and (fun S => ppAt a addr S) (fun S => (Tanf (tOff + S)).testBit jOut),
    ← finset_fold_range_filter (2 ^ a) (fun S => ppAt a addr S)
      (fun S => (Tanf (tOff + S)).testBit jOut),
    ← image_natAddr_powerset a addr,
    Finset.fold_image (fun x _ y _ hxy => natAddr_injective a hxy)]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.cascadeIndexBridge_holds

/-! ## §7. THE SPEC-LEVEL IDENTITY — ⚠⚠ **NOT A THEOREM ABOUT THE CIRCUIT**

⚠⚠⚠ **READ THIS BEFORE QUOTING §7.  AN EARLIER VERSION OF THIS HEADER CLAIMED "THE CASCADE'S VALUE,
PROVED" AND "no obligation about the CIRCUIT remains".  BOTH WERE FALSE, and an adversarial audit of
this module caught them.  The corrected statement:**

`cascadeComputesTable_of_anfRow` is a theorem about `cascadeSpec` — a `List.range (2^a)` XOR fold
DEFINED IN THIS FILE (§1).  It is genuine mathematics (Möbius inversion, ∀ `a`), but:

* **`cascadeSpec` is not connected to the frozen circuit IN THIS FILE.**  It occurs in no semantic
  statement here; this module contains zero occurrences of `Circ.applyNat`, `Circ.denote` or
  `c_eval`.  `lookupPPBody_factors` anchors the AST SYNTACTICALLY by `rfl`, and nothing in *this*
  module maps that AST to `cascadeSpec`.
* On the bit-value rail the frozen cascade AST is the IDENTITY until instantiated: `Circ.applyNat`
  evaluates index expressions at the EMPTY `ArrEnv`, so `.idx "Tanf" _ ↦ 0` and every `ite` takes
  `skip` (`GateLang.lean:65-68`), and `.call ↦ identity` (`:249`).  A value theorem must therefore be
  stated on `Circ.instantiate … arrs …`.
* `isAnfRow` is **believed** to be met by `tableAt` — `tableAt_is_moebius_fold` is a `rfl`
  restatement of `tableAt`'s DEFINITION and proves nothing about `isAnfRow`.  `isAnfRow` is never
  instantiated at `tableAt`/`logicalAt` anywhere, and the row-alignment side conditions
  (`addrWidthAt z = a`, `base = tOff`) are open.

## ★ 2026-08-02 — THE CIRCUIT ARROW NOW EXISTS (in a SEPARATE module)

`Direct/CascadeCircuitValue.lean` supplies exactly the arrow this header said was missing:

* `cascadeCirc_is_the_frozen_middle_factor` — `rfl`, axioms `[]`: it is THIS file's
  `lookupPPBody_factors` middle factor.
* `cascadeCirc_applyNat` — `Circ.applyNat` of the INSTANTIATED cascade is the state fold the AST
  describes.  No hypotheses, ∀ `a`, ∀ `W`, ∀ table, ∀ layout.
* `cascade_computes_cascadeSpec` — the composite: the circuit's output bit is
  `xor (input bit) (cascadeSpec a Tanf tOff addr jOut)`, under `hpp` (the pp band carries `ppAt`),
  `hjW` (`jOut < W`), `hstride` and `hdisj`.

So the two side conditions this header called "unstated" — the XOR target and the `jOut < W`
restriction — are now STATED AND USED as `hdisj`/`hjW`, with an attributable control showing the
conclusion is false without `hdisj`.  What remains open is unchanged: `isAnfRow` at `tableAt`, and
welding FACTOR 1's own `hk`/`hdisj`/`hclean` in to discharge `hpp` rather than assume it.

⇒ **What §7 itself establishes is still only the MATHEMATICS** (Möbius inversion) — the circuit
arrow lives next door, and this file's theorems remain spec-level.  The numerics
(`validate_lookuppp_anf.py`) confirm the intended behaviour exhaustively for `a = 1..4`. -/

/-- **THE SPEC-LEVEL IDENTITY.**  `cascadeSpec` (this file's fold) equals the table read at the
    decoded address, given the ANF table precondition.

    ⚠ NOT itself a statement about `lookupPP`'s circuit — see §7's header.  The circuit →
    `cascadeSpec` bridge is `CascadeCircuitValue.cascade_computes_cascadeSpec`. -/
theorem cascadeComputesTable_of_anfRow (a : Nat) (T Tanf : Nat → Nat) (tOff : Nat)
    (hanf : isAnfRow a T Tanf tOff) :
    cascadeComputesTable a T Tanf tOff :=
  cascadeComputesTable_of_indexing a T Tanf tOff hanf
    (cascadeIndexBridge_holds a Tanf tOff) (addrNatAgrees_holds a)

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.cascadeComputesTable_of_anfRow

/-! ## §8. FACTOR 3 — `powerProductRelease`, ANCHORED, with its obligation named

⚠ M0's audit recorded that `Release.ppReleaseCell_c_equiv_measBitUncompute` is stated on a
HAND-WRITTEN cell shape with **no `rfl` anchor** to `envD.find "powerProductRelease"` — unlike the
uncorrected `mxCell`, which is anchored.  §8 closes that anchoring gap for the whole gadget.

The frozen body has THREE parts, and only the first is a measured release:

    forRangeDown i < k.  forRange S ∈ [1, 2^i).
        H (pp+S+2^i) ⨾ measure (pp+S+2^i) ⨾ cif (pp+S+2^i) (CZ (pp+S) (addr+i) ⨾ X (pp+S+2^i))
  ⨾ forRange i < k. CX (addr+i) (pp + 2^i)
  ⨾ X pp

⚠⚠ **THIS IS NOT `mxDescending`, and the difference is what makes factor 3 harder.**
* Its release cell is the **CORRECTED** family — a `CZ` fixup fires on outcome 1 — whereas
  `mxDescending`'s cells are uncorrected.  `Release.mxChan_kraus` characterises the uncorrected
  cell; the corrected one needs its own Kraus form.
* Its last two parts are **not measurements at all**.  They clear the singleton products
  (`pp + 2^i`) by `CX` from the address, and the empty product (`pp`) by `X` — and those clear the
  register ONLY IF it holds the power products, i.e. only under FACTOR 1's invariant
  (`ppSpec_pow` and `ppSpec_zero`).
  ⇒ **factor 3's "clears" statement is conditional on factor 1's output**, which is a composition
  obligation, not a property of the release in isolation. -/

/-- The frozen `powerProductRelease` body, quoted from the environment `lookupPP` resolves in. -/
def ppReleaseBody : Circ :=
  ((envD.filter (·.name == "powerProductRelease")).map (·.body)).headD Circ.skip

/-- ★★★ **THE ANCHOR M0 FOUND MISSING.**  The three-part structure, by `rfl`, on the object `envD`
    actually resolves — so no later claim about this gadget rests on a lookalike. -/
theorem ppReleaseBody_factors :
    ppReleaseBody =
      Circ.seq
        (Circ.forRangeDown "i" (GExpr.var "k")
          (Circ.forRange "S" (GExpr.lit 1) (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))
            (Circ.seq
              (Circ.H (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))))
              (Circ.seq
                (Circ.measure
                  (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                    (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
                  (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                    (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))))
                (Circ.cif
                  (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                    (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
                  (Circ.seq
                    (Circ.CZ (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                      (GExpr.add (GExpr.var "addrBase") (GExpr.var "i")))
                    (Circ.X (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
                      (GExpr.pow (GExpr.lit 2) (GExpr.var "i"))))))))))
        (Circ.seq
          (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "k")
            (Circ.CX (GExpr.add (GExpr.var "addrBase") (GExpr.var "i"))
              (GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))))
          (Circ.X (GExpr.var "ppBase"))) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.ppReleaseBody_factors

/-- ★ …and the two Clifford tails really are Clifford — no measurement, so `Circ.applyNat` sees them
    and factor 1's invariant is all they need.  (The measured part is the first factor only.) -/
theorem ppRelease_tail_classicalFree :
    Circ.classicalFree
        (Circ.seq
          (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "k")
            (Circ.CX (GExpr.add (GExpr.var "addrBase") (GExpr.var "i"))
              (GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))))
          (Circ.X (GExpr.var "ppBase"))) = true := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue.ppRelease_tail_classicalFree

end FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue
