/-
  FormalRV.Examples.DJ.Spec — **§1 DEUTSCH–JOZSA, AS A `GadgetSpec`.**  STATEMENT ONLY; NOTHING IS PROVED
  HERE THAT IS NOT MARKED AS PROVED.

  `FormalRV/QParamSpec/SPECS.md` §1 states five lines in PROSE.  Prose cannot be discharged.  This file turns
  each into a FIELD of `FormalRV.QParamSpec.GadgetSpec` (`FormalRV/QParamSpec/Norm.lean:119`), so that a missing
  line is a TYPE ERROR rather than an omission nobody notices.

  ## How "statement without proof, and no `sorry`" is achieved

  `GadgetSpec` has eight PROOF fields.  A `sorry`-free file cannot fill them, and a `sorry`-ful one
  is worse than useless.  So the deliverable is a FUNCTION

      `djSpec : DJObligations → GadgetSpec`

  whose hypothesis is exactly those eight obligations, one field each (`§8`).  Every `Prop` in it is
  forced to typecheck at the record's own field types, the circuit is carried, and the moment the
  proof lane discharges `DJObligations` the record exists — with no restatement, because `djSpec` is
  the only place the fields are assembled.  ★ Nothing here is weaker than the record: `djSpec h` IS a
  `GadgetSpec`, so `GadgetSpec.S_on_the_circuit` applies to it verbatim (`§8`).

  ## ⚠ WHAT IS PROVED HERE, AND IT IS DELIBERATELY LITTLE

  Four groups, none of them the spec:
    * `§1`  ★★ **THE WHOLE DEUTSCH–JOZSA PROMISE** — both halves, and as an IFF (`dj_promise`).
            Because `djOracle` is a DEFINITION, the promise is a fact about a NUMBER, so it is a
            THEOREM here and not a hypothesis.  ⚠ It was an obligation in the first draft of this
            file; it is now discharged and the `DJObligations.promise` field is GONE (`§8`);
    * `§3`  that the joint Born read-off is the SHIPPED one at a single wire (`probAllRecordsZero_one`)
            — the evidence that `§3` is a MERGE and not a sixth semantics;
    * `§9`  ⚠ TWO VACUITY FINDINGS AGAINST THE NORM AND AGAINST THE SHIPPED DEPTH MODEL, as
            compiled facts, because a finding stated in a comment is not a finding;
    * `§7`  that the falsifying configuration violates exactly ONE `W` clause — attributability.

  ## ⚠ DELTA AGAINST `SPECS.md` §1 — every line I changed, and which way

  | line | `SPECS.md` §1 says | here | direction |
  |---|---|---|---|
  | `W` | "`n ≥ 1`; `a < 2ⁿ`; records disjoint from `[0,n]`" | + the two BAND-FITS-`dim` clauses `W2`/`W3` | **STRONGER** (they were absent; `proj q dim b` at `q ≥ dim` is not the projector the claim is about) |
  | `W` promise | "`a = 0 ⟹` constant, `a ≠ 0 ⟹` balanced" — a THEOREM, unproved | `dj_promise` (§1): the same, PROVED, and as an **`↔`** — constant **iff** `a = 0` | **STRONGER** — a disjunction becomes a dichotomy, so the decision problem is identified rather than assumed.  ⚠ It was a `DJObligations` field in this file's first draft; that field is DELETED |
  | `S` | "probability that all `n` record slots read `0`" | `probAllRecordsZero` = `Tr(P ρ Pᴴ)` over the record BAND, from `pureOf dim (fun _ => false)` | **SHARPENED** — "probability" was undefined on the canonical path; `§3` defines it |
  | `A` | "target borrowed and returned in `|−⟩`, not `|0⟩`" | `A1` inputs ARE `|0⟩`; `A2` target IS `|−⟩`; ★ `A3` target is **NOT** `|0⟩` | **STRONGER** — `A1` was not stated at all, and `A3` makes the honesty refutable |
  | `R` count | "`2n+2` H, `1` X, `n` meas, plus the oracle's own cost (a parameter)" | `cliff = 3n + 2 + popCount_n(a)`, `meas = n` | ⚠ **CORRECTED**: the H count is `2n+1` not `2n+2`; the `n` Clifford fixup gates of the readout cell were MISSING (⚠ this row said `4n + 2` while the cell was `mzRecord`; `mzInto` drops the `CX` copy, so it is `3n + 2` — re-measured, §6); and the oracle's cost is not a parameter — the oracle is DEFINED, so it is `popCount` |
  | `R` depth | "`4 + depth(U_f) + 1`" | `if p = 0 then 4 else p + 5`, `p := popCount_n(a)` | ⚠ **CORRECTED** (the `p = 0` case is a different number).  ⚠ Was `5 / p + 6` while the readout cell was `mzRecord`; `mzInto` lowers to two operations per trip instead of three, so the band is one layer shallower |
  | `N` moves | "the two demo instances are MAXIMALLY separated" | kept, as an `∃` over two `W`-admitted environments | same |
  | `N` false at | "`n = 0` (zero-trip)" | ⚠ **REPLACED** by `n = 1, a = 2` | ⚠ **REPAIRED**: at `n = 0`, `W5` forces `a = 0`, and `recProj` degenerates to `1`, so `S` reads `1 = 1` — `n = 0` is a VACUITY, not a falsification.  `§9` shows the degeneracy is real; `§7` gives a configuration where `S` is genuinely FALSE |

  Everything above is a spec CHANGE and is listed as one.  Nothing was weakened silently.

  ## ⚠ SECOND PASS — lane ATTACK:DJ, 2026-08-14.  What the adversarial review changed

  The file above was reviewed against the eight probes this repo has been burned by (deletion test,
  zero-trip, unsatisfiable hypothesis, permissive constant, reference-circuit smell, `A` folded into
  `S`, `N` that does not witness, `R` that elaborates).  `R` does NOT elaborate (`Circ.pevalAt`,
  §6) and there is no reference circuit (`dj_S` names `probAllRecordsZero`, not another `Circ`).
  Five things did not survive:

  | # | defect | direction |
  |---|---|---|
  | 1 | **`dj_N_moves` was an INSTANCE of `dj_S`.**  Both probability clauses are `dj_S` at the two demo envs unfolded, and `dj_W 8` holds at both — so the field followed from `lowers` + `S_holds` and guarded nothing. | **STRONGER** — added `CB ≠ CC`, which no instance of `S` implies (§7) |
  | 2 | **`dj_W` was never shown SATISFIABLE.**  Every obligation is guarded by `dj_W dim env →`; the file carried only the NEGATIVE control, which by construction does not satisfy `W`.  An unsatisfiable `W` makes all five semantic fields vacuously true. | **NEW GUARD** — `dj_W_is_satisfiable` (§7), proved |
  | 3 | **Nothing compiled said the program DECIDES Deutsch–Jozsa.**  `dj_S` spoke about the NUMBER `a`; `dj_promise` spoke about `f_a`; the composition was PROSE ONLY. | **NEW** — `dj_decides_constancy` (§8), proved from `DJObligations` |
  | 4 | **A false "LOAD-BEARING" convention note** claimed `dj_S` reads the band through big-endian `funbool_to_nat` and owed an endianness bridge.  `funbool_to_nat` is not in this file and `recProj` is a product of per-wire projectors, so no bridge is owed. | **CORRECTED** (§1.1) |
  | 5 | **`R`'s `meas := n` is the COST MODEL's count, not the program's.**  `cif` is priced at its body but LOWERS to `Com.meas`, so the `S`-path lowering has `2n` measurement nodes against `R`'s `n`. | **RECORDED** (§6) — the equation stated is true; the reading "measures `n` times" is not |

  Two further limits are now stated rather than implied: `loopsLiveSource` is blind to the oracle's
  own loop (`loopsRun` has no `.call` arm, §8), and `A3` is, up to normalisation of `ρ`, a
  consequence of `A2` (§5) — kept because its documentary role is real, but it is not an
  independent guard.

  ## ⚠⚠ THIRD PASS — 2026-08-17.  THE RECORD BAND MOVED, AND THREE CLAIMS CHANGED WITH IT

  `programs/DJ.prog` now declares `program[q: rec + n, c: n]` and `FormalRV/QParamSpec/Parser.lean` resolves a
  program's PRIVATE, 0-based classical register immediately above its qubit width.  So record slot
  `i` is the physical wire `(rec + n) + i` where it was `rec + i`.  ★ `rec` is no longer a wire
  index at all; `djRecBase env = djRec env + djN env` is (§0).

  This is an OFFSET, not a mechanism.  `recBandAssign`, `recStep`, `recBand_minusAt`,
  `probAllRecordsZero`, `recProj` and `sched_recordBand` all take the band base as a PARAMETER and
  are untouched; only what DJ PASSES for it changed.  Three claims did change CONTENT, and none of
  them was weakened:

  | # | claim | old | new | why |
  |---|---|---|---|---|
  | 1 | `dj_S` / `dj_decides_constancy` / `dj_R`'s read-off band | `probAllRecordsZero … (djRec env) (djN env)` | `… (djRecBase env) (djN env)` | ⚠ **THE OLD STATEMENT WOULD HAVE BECOME REFUTABLE, NOT MERELY STALE.**  Under `W4` the wires `[rec, rec+n)` are untouched padding, so it would report `1` at every environment and the `a ≠ 0` branch would be FALSE.  Same content, correct wires |
  | 2 | `dj_W`'s `W3` | `rec + n ≤ dim` | `rec + n + n ≤ dim` | "the record band fits" — same sentence, new arithmetic.  ⚠ This STRENGTHENS the precondition, which is why it is listed |
  | 3 | `dj_N_moves`, `dj_W_is_satisfiable` | at `dim = 8` | at `dim = 10` | consequence of (2): at `n = 3, rec = 4` the device is `rec + n = 7` qubits plus `n = 3` records.  Same environments, same program |

  And `dj_N_false_at`'s witness moved with the band: at `djEnvOverflow` (`n = 1, rec = 2`, `dim = 4`)
  the record wire is `3`, not `2` — re-measured, `djEnvOverflow_lowering` is still `rfl`.

  ⚠ **NOTHING IN `R` MOVED.**  Cost and depth were re-measured at all twelve `#guard` points and are
  unchanged (`3n + 2 + p` Cliffords, `n` measurements, depth `p + 5` / `4`): `sched_recordBand`
  depends on the band base only through "record wires are untouched when the readout starts", which
  `W4` supplies at `rec + n` exactly as it did at `rec`.  The expected delta is NOT there and that
  is the report.

  ## ⚠ TWO STALE CLAIMS FOUND WHILE DOING IT — NEITHER CAUSED BY THE OFFSET

  Both date from the `Circ.mzRecord` ⟶ `Circ.mzInto` migration and both were carried by PROSE that
  no `#guard` looked at:

  * the operation count `5n + 2 + p` (`djSups`, `djWires`, `opWires_djPeval`, `dj_R_depth`, §12.8).
    Re-measured: `(djWires (envAt n a (n+1))).length` is `7, 11, 17, 22, 22` at
    `(n,a) = (1,1), (2,1), (3,7), (4,15), (5,0)`, i.e. **`4n + 2 + p`**.  The readout cell went from
    three operations per trip to two and the total was never updated.  CORRECTED in place.
  * the header `R`-count row said `cliff = 4n + 2 + popCount`; §6's `djCost` says `3n + 2 +
    popCount` and the `#guard` at eight points agrees with §6.  The ROW was wrong.  CORRECTED.

  And one check that was never a check: §10's `W4` witness was an `#eval` asserting that `rec = 0`
  makes the readout emit `CX(0, 0)`.  An `#eval` cannot fail, and the string does not occur —
  `mzInto` has no `CX` leg.  Replaced by two `#guard`s on what `W4` actually excludes now: at
  `rec = 0` record slot `0` IS the target wire `n`.
-/
import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
-- ★ REUSE, NOT REBUILD: `circDepth` is the repo's own ASAP depth model, whose docstring
-- (`ExH_QFT.lean:938-946`) says in as many words that it is "the merge the depth clause of `R`
-- requires".  Verified green at HEAD before importing.
import FormalRV.QParam.ExH_QFT
-- ★ REUSE: `outcomeProb` is the repo's Born read-off over `c_eval` output, and `pureOf` is its
-- basis state.  §3 generalises `outcomeProb` from one wire to a BAND and proves the two agree.
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (circDepth)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open Matrix

/-! ## §0. The object under spec, and its three parameters

⚠ `djProg` is an `abbrev` of `FormalRV.QParamSpec.Programs.dj`, NOT a copy.  One program, one place
(`SPEC_NORM.md` rule 4); `djSpec_prog` (§8) pins the identity by `rfl`. -/

/-- **THE CIRCUIT.**  `FormalRV/QParamSpec/Programs.lean:35`. -/
abbrev djProg : Circ := FormalRV.QParamSpec.Programs.dj

/-- **WHERE ITS ONE `call` RESOLVES.**  `djOracle` is `FormalRV/QParamSpec/Oracles.lean:71`. -/
abbrev djGenv : GadgetEnv := FormalRV.QParamSpec.Oracles.exerciseGadgets

/-- The input-band width, read out of the environment exactly as the program reads it. -/
def djN (env : VarEnv) : Nat := (GExpr.var "n").eval env []
/-- The secret.  ★ A NUMBER, not an opaque oracle environment — that is the point of §1. -/
def djA (env : VarEnv) : Nat := (GExpr.var "a").eval env []
/-- The `rec` parameter.  ⚠⚠ **IT IS NO LONGER THE BASE OF THE RECORD BAND — CHANGED 2026-08-17.**
    `programs/DJ.prog` now declares `program[q: rec + n, c: n]`: `rec + n` is the program's QUBIT
    width and `c` is a PRIVATE, 0-BASED classical register that `FormalRV/QParamSpec/Parser.lean` places
    immediately above it.  So `rec` is the width of the data-plus-padding band and the records
    start at `rec + n`.  Use `djRecBase`, never `djRec`, wherever a WIRE is meant. -/
def djRec (env : VarEnv) : Nat := (GExpr.var "rec").eval env []

/-- **THE BASE OF THE RECORD BAND, ON THE DEVICE.**  Record slot `i` is the physical wire
    `djRecBase env + i` — the surface's `measure i -> c[i]` resolved against `q: rec + n`.

    ⚠ Every claim in this file that used to read `djRec env + i` reads `djRecBase env + i` now.
    The move is an OFFSET, not a mechanism: `recBandAssign`, `recBand_minusAt`, `recStep`,
    `probAllRecordsZero` and `sched_recordBand` all take the band base as a PARAMETER and are
    untouched; only what DJ passes for it changed. -/
def djRecBase (env : VarEnv) : Nat := djRec env + djN env

/-- Elaboration fuel.  ⚠ A CONSTANT, and that is a claim: `Circ.instantiate` unrolls a loop at ONE
    fuel level (`GateLang.lean:1261`, the `foldl` passes `fuel` unchanged into the body), so the
    fuel this program needs is bounded by its AST depth and does NOT grow with `n`.  `64` is the
    same figure `FormalRV/QParamSpec/DJ.lean:32` already uses; the `lowers` obligation is what checks it. -/
def djFuel : VarEnv → Nat := fun _ => 64

/-! ## §1. ★★★★★★ THE PROMISE IS A THEOREM, NOT A HYPOTHESIS

`djOracle` is DEFINED (`FormalRV/QParamSpec/Oracles.lean:71`): one `CX i n` for each `i < n` with bit `i` of
`a` set.  So the function it realises is the 𝔽₂-linear functional `f_a(x) = ⟨a, x⟩ mod 2`, and the
Deutsch–Jozsa promise — *constant or balanced* — is a fact about a NUMBER.

⚠ This is where the spec is strongest, and it is also where `W5` (`a < 2ⁿ`) earns its place: the
oracle loop only tests bits BELOW `n`, so `a = 2ⁿ` is a nonzero secret realising the CONSTANT
function.  §7 turns that into the falsifying configuration. -/

/-- `f_a(x) = ⟨a, x⟩ mod 2` over the low `n` bits — the function `djOracle` realises.
    Structural, not a `foldl`, so induction on `n` is available to the proof lane. -/
def djF : Nat → Nat → Nat → Bool
  | 0,     _, _ => false
  | (k+1), a, x => xor (a.testBit k && x.testBit k) (djF k a x)

/-- **PROVED — the CONSTANT half.**  `a = 0 ⟹ f_a ≡ 0`. -/
theorem djF_zero (n x : Nat) : djF n 0 x = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [djF, ih]

/-! ### §1.1–§1.3 — the three lemmas the balanced half needs.

⚠ **CONVENTION NOTE — CORRECTED 2026-08-14 (lane ATTACK:DJ).**  The draft of this note claimed that
`S` (§4) "reads the record band through the repo's own BIG-endian `funbool_to_nat`", and owed a
little-endian to big-endian bridge on that basis.  **THAT WAS FALSE.**  `funbool_to_nat` occurs NOWHERE in
this file; `dj_S` reads the band through `recProj` (§3), a PRODUCT OF PER-WIRE PROJECTORS, and a
conjunction over wires is invariant under any relabelling of them.  `dj_S` therefore carries NO
bit-order convention and NO endianness bridge is owed.  ⚠ A note asserting a hazard the statement
does not contain is itself a defect: it invites the proof lane to insert a conversion that would
change the spec by one bit.  What IS the convention, and it is the only one: `djF n a x` reads bit
`i` of `x` for wire `i`, exactly as the oracle's `GPred.testBit (var "a") (var "i")`
(`Oracles.lean:74`) does — that AGREEMENT, not a fix-up, is what `S_holds` consumes.

⚠ Retained from the draft because it IS true: the promise below is unaffected by any relabelling of
the input wires, because a relabelling is a bijection of `range (2ⁿ)`.  Deleted from the draft: the
claim that "the bridge from `djF` to `dj_S` is NOT" — there is no such bridge to build. -/

/-- **§1.1 — `djF n a` reads only the LOW `n` BITS of its argument.**  Needed twice below, and it
    is also the formal content of "the oracle loop runs over `i < n`". -/
theorem djF_congr (a : Nat) : ∀ (n x y : Nat), (∀ i, i < n → x.testBit i = y.testBit i) →
    djF n a x = djF n a y := by
  intro n
  induction n with
  | zero => intro x y _; rfl
  | succ k ih =>
      intro x y h
      simp only [djF]
      rw [h k (Nat.lt_succ_self k), ih x y (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- **§1.2 — ★ THE INVOLUTION FLIPS THE VALUE.**  At any set bit `j < n` of the secret,
    `x ↦ x ^^^ 2ʲ` negates `f_a`.  This is the whole content of "a nonzero 𝔽₂-linear functional is
    2-to-1": the map is a fixed-point-free involution of `range (2ⁿ)` exchanging the two fibres. -/
theorem djF_flip (a : Nat) : ∀ (n j x : Nat), j < n → a.testBit j = true →
    djF n a (x ^^^ 2 ^ j) = ! djF n a x := by
  intro n
  induction n with
  | zero => intro j x hj _; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro j x hj ha
      have hbits : ∀ i, i ≠ j → (x ^^^ 2 ^ j).testBit i = x.testBit i := by
        intro i hi
        rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (Ne.symm hi), Bool.xor_false]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hk : (x ^^^ 2 ^ j).testBit k = x.testBit k := hbits k (by omega)
        simp only [djF, hk, ih j x hlt ha]
        cases (a.testBit k && x.testBit k) <;> cases (djF k a x) <;> rfl
      · subst heq
        have hself : (x ^^^ 2 ^ j).testBit j = ! x.testBit j := by
          rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
          cases x.testBit j <;> rfl
        have hrest : djF j a (x ^^^ 2 ^ j) = djF j a x :=
          djF_congr a j _ _ (fun i hi => hbits i (by omega))
        simp only [djF, hself, hrest, ha]
        cases x.testBit j <;> cases (djF j a x) <;> rfl

/-- **§1.3 — ★ WHY `W5` IS A `W` CLAUSE.**  A nonzero secret that FITS IN `n` BITS has a set bit
    BELOW `n` — and the oracle loop only reads bits below `n`.  Drop `a < 2ⁿ` and this fails: `§7`'s
    `a = 2` at `n = 1` is nonzero with no set bit in range, so §1.2 has no `j` to work with. -/
theorem djF_exists_set_bit (a n : Nat) (h0 : a ≠ 0) (hlt : a < 2 ^ n) :
    ∃ j, j < n ∧ a.testBit j = true := by
  by_contra hcon
  apply h0
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  rw [Nat.zero_testBit]
  by_cases hi : i < n
  · by_contra hb
    exact hcon ⟨i, hi, by simpa using hb⟩
  · exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **★★★★★★ PROVED — THE BALANCED HALF.**  `0 < n`, `a < 2ⁿ`, `a ≠ 0 ⟹ |f_a⁻¹(1)| = 2ⁿ⁻¹`.

    The fibre over `1` and the fibre over `0` are exchanged by `x ↦ x ^^^ 2ʲ` (§1.2), which is
    injective and maps `range (2ⁿ)` into itself (`Nat.xor_lt_two_pow`), so the two have equal
    cardinality and sum to `2ⁿ`. -/
theorem djF_balanced (n a : Nat) (hn : 0 < n) (hlt : a < 2 ^ n) (h0 : a ≠ 0) :
    ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).card = 2 ^ (n - 1) := by
  obtain ⟨j, hjn, hja⟩ := djF_exists_set_bit a n h0 hlt
  have h2j : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by omega) hjn
  have hinv : ∀ x : Nat, (x ^^^ 2 ^ j) ^^^ 2 ^ j = x := by
    intro x; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hinj : Function.Injective (fun x : Nat => x ^^^ 2 ^ j) := by
    intro x y hxy
    have h := congrArg (fun z => z ^^^ 2 ^ j) hxy
    simpa [hinv] using h
  have himg : (Finset.range (2 ^ n)).filter (fun x => ¬ (djF n a x = true))
      = ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).image
          (fun x => x ^^^ 2 ^ j) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hy, hfy⟩
      refine ⟨y ^^^ 2 ^ j, ⟨Nat.xor_lt_two_pow hy h2j, ?_⟩, hinv y⟩
      rw [djF_flip a n j y hjn hja]
      simpa using hfy
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      refine ⟨Nat.xor_lt_two_pow hx h2j, ?_⟩
      rw [djF_flip a n j x hjn hja, hfx]
      simp
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ n))
      (fun x => djF n a x = true)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_range] at hsum
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  omega

/-- **THE SPEC LINE, KEPT AS A CITABLE `Prop`** — and now discharged immediately below.  It was a
    field of `DJObligations` in the first draft of this file; that field is gone. -/
def dj_promise_balanced : Prop :=
  ∀ n a : Nat, 0 < n → a < 2 ^ n → a ≠ 0 →
    ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).card = 2 ^ (n - 1)

/-- **PROVED.** -/
theorem dj_promise_balanced_holds : dj_promise_balanced := djF_balanced

/-- **★★★★★★ THE DEUTSCH–JOZSA PROMISE, IN ONE STATEMENT, AND AS AN IFF.**

    Under `W1` (`0 < n`) and `W5` (`a < 2ⁿ`) — and under NOTHING else —
    * `f_a` is CONSTANT **iff** `a = 0`, and
    * otherwise it is exactly balanced.

    ★ The `↔` is the strengthening that matters: the textbook promise is a DISJUNCTION assumed of an
    opaque oracle, and here it is a dichotomy PROVED of the defined one, with the decision problem
    identified — "is the black box constant?" *is* "is `a = 0`?".  That is what makes `S` (§4) a
    statement about Deutsch–Jozsa rather than about an arbitrary circuit.

    ⚠ Both hypotheses are `W` clauses, and neither is removable: without `0 < n` the function is the
    empty one (constant AND vacuously "balanced" at `2⁻¹ = 1`… `2^(0-1) = 2^0 = 1 ≠ 0`, so the
    balanced arm is outright FALSE at `n = 0`); without `a < 2ⁿ`, `§7`'s configuration is a
    counterexample to the forward direction. -/
theorem dj_promise (n a : Nat) (hn : 0 < n) (ha : a < 2 ^ n) :
    ((∀ x, djF n a x = false) ↔ a = 0)
      ∧ (a ≠ 0 → ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).card = 2 ^ (n - 1)) := by
  refine ⟨⟨fun hconst => ?_, fun h0 x => by subst h0; exact djF_zero n x⟩,
          fun h0 => djF_balanced n a hn ha h0⟩
  by_contra h0
  have hcard := djF_balanced n a hn ha h0
  have hpos : 0 < ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).card := by
    rw [hcard]; exact pow_pos (by omega) (n - 1)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hx
  have h1 := hx.2
  rw [hconst x] at h1
  exact Bool.noConfusion h1

/-! ## §2. `W` — WELL-FORMEDNESS.  HIGHEST PRIORITY, AND FIVE CLAUSES

Each clause is here because WITHOUT IT the rest of the spec is about a different operator.  The
`SPECS.md` prose had three of the five; `W2`/`W3` are new (see the delta table in the header). -/

/-! ### **`dj_W dim env` — the precondition, as the record's `W` field.**

    * `W1  0 < n`      — at `n = 0` every loop is zero-trip, the program elaborates to `X(0) ⨾ H(0)`
                         and NO record is ever written (`§9`, compiled).  `S` would then be a claim
                         about an empty band, which `recProj` reports as `1` unconditionally.
    * `W2  n + 1 ≤ dim` — the data band `[0,n]` fits.  `BaseUCom.proj q dim b` at `q ≥ dim` is not
                         the projector `S`/`A` are about, so this is a precondition of MEANING.
    * `W3  rec + n + n ≤ dim` — the record band fits, same reason.  ⚠⚠ **THE ARITHMETIC CHANGED
                         2026-08-17 AND THE CLAUSE'S CONTENT DID NOT.**  It read `rec + n ≤ dim`
                         while the band was `[rec, rec+n)`; the band is now `[rec+n, rec+2n)`
                         (`djRecBase`), so "the record band fits" is `rec + n + n ≤ dim`.  This
                         STRENGTHENS the precondition — see the header delta table.
    * `W4  n < rec`     — records disjoint from the data band `[0,n]`.  ⚠ Without it the readout
                         cell `mzInto i (rec+n+i)` collides with the data band: at `rec = 0` slot
                         `i` IS wire `n + i`, so slot `0` aliases the TARGET (`§10`, `#guard`-shown).
    * `W5  a < 2ⁿ`      — the secret lives in the band the oracle reads.  ⚠ THE LOAD-BEARING ONE:
                         drop it and `f_a` can be constant with `a ≠ 0`, which falsifies `S`
                         outright (`§7`).

    Note `djN`/`djA`/`djRec` return `0` for an unbound name, so `W1` already forces `env` to bind
    `"n"`; no separate "env is well-formed" clause is needed.

    ⚠⚠ **THE FIVE CLAUSES ARE NOT WRITTEN HERE ANY MORE — 2026-08-19.**  They are the `requires`
    line of `FormalRV/Examples/DJ/DJ.prog`'s `spec program:` block, and `dj_requires` below IS that
    line's parse (`spec_def`, the same mechanism and the same file read as `prog_def dj`).  `dj_W`
    is the `holds` of it under the ONE interpreter.  So the precondition and the circuit it is a
    precondition FOR now come from one text, and the copy that could drift is gone.
    `dj_W_eq` immediately below pins that the meaning did not move — by `Iff.rfl`, i.e. the two
    are DEFINITIONALLY equal, not merely equivalent. -/
spec_def dj_requires from "FormalRV/Examples/DJ/DJ.spec" for "program"

/-- **`dj_W dim env` — the precondition, as the record's `W` field.**  The `holds` of the parsed
    `requires`; see the five clauses above and in the `.prog` file. -/
def dj_W (dim : Nat) (env : VarEnv) : Prop := dj_requires.holds dim env []

/-- ★★★ **THE PIN: THE PARSED PRECONDITION IS THE ONE THIS FILE ALWAYS PROVED UNDER.**

    `Iff.rfl` — so it is a DEFEQ, not an equivalence, and every consumer that projects `dj_W`
    (`hw.1`, `hw.2.2.2.2`) or `show`s it at a closed environment keeps working untouched.

    ⚠ WHERE IT IS NEEDED EXPLICITLY.  An `obtain ⟨…⟩ := hw` gets its hypotheses' STATED types from
    whnf of `dj_W dim env`, which names `GExpr.eval (("dim", dim) :: env) …` rather than `djN env`.
    Those are defeq, but `omega` matches atoms SYNTACTICALLY, so an `obtain` whose result feeds
    `omega` must go through `(dj_W_eq _ _).mp` to recover the `djN`/`djRec`/`djRecBase` spelling.
    Four sites below do exactly that, and it is the whole cost of the migration. -/
theorem dj_W_eq (dim : Nat) (env : VarEnv) :
    dj_W dim env ↔
      (0 < djN env
       ∧ djN env + 1 ≤ dim
       ∧ djRecBase env + djN env ≤ dim
       ∧ djN env < djRec env
       ∧ djA env < 2 ^ djN env) := Iff.rfl

/-! ## §3. THE ONE DEFINITION THIS LANE ADDS — and it is a MERGE, not a rail

⚠ `FormalRV/QParamSpec/Norm.lean:296` records the residual: *"`S` for a measured program has no helper
yet … `FormalRV/QParam/` ships no probability read-off"*.  That is half right.  `FormalRV/Shor/
ProgramAdapters/Semantics/Measured/CircBornRail.lean:49` DOES ship one —

    `outcomeProb dim ρ n b = (Tr (P_b ρ P_bᴴ)).re`

— over exactly the objects `c_eval` produces.  It is SINGLE-WIRE, and Deutsch–Jozsa reads `n` wires
JOINTLY, which is not the product of the marginals.  So the only thing added here is the band
generalisation, with the same formula, the same projector `BaseUCom.proj` and the same `.re`.

★ `probAllRecordsZero_one` PROVES the two agree at one wire.  That is the evidence that this is an
extension of the canonical read-off and not a second one. -/

/-- The projector onto "every wire of `[rec, rec+n)` reads `0`".

    `List.prod`, not `Finset.prod`: matrix multiplication is not commutative, so `∏` over a `Finset`
    does not typecheck.  The factors DO commute (distinct wires), which is why the order is
    immaterial — but that is a theorem, not a typeclass. -/
noncomputable def recProj (dim rec n : Nat) : Square dim :=
  ((List.range n).map (fun i => BaseUCom.proj (rec + i) dim false)).prod

/-- **THE JOINT BORN READ-OFF.**  `Tr(P ρ Pᴴ)`, exactly `CircBornRail.outcomeProb`'s formula with
    the one-wire projector replaced by the band projector. -/
noncomputable def probAllRecordsZero (dim : Nat) (ρ : DensityMat dim) (rec n : Nat) : ℝ :=
  (Matrix.trace (recProj dim rec n * ρ * (recProj dim rec n)ᴴ)).re

/-- **PROVED — AT ONE WIRE IT IS THE SHIPPED READ-OFF.**  No second rail. -/
theorem probAllRecordsZero_one (dim : Nat) (ρ : DensityMat dim) (r : Nat) :
    probAllRecordsZero dim ρ r 1 = outcomeProb dim ρ r false := by
  show (Matrix.trace (((List.range 1).map (fun i => BaseUCom.proj (r + i) dim false)).prod * ρ *
        (((List.range 1).map (fun i => BaseUCom.proj (r + i) dim false)).prod)ᴴ)).re = _
  simp [outcomeProb]

/-- ⚠ **PROVED — AND AT ZERO WIRES IT IS CONTENT-FREE.**  `recProj dim rec 0 = 1`, so
    `probAllRecordsZero dim ρ rec 0 = (Tr ρ).re = 1` for every normalised state.  ★ THIS is why
    `W1` is a clause and not a convenience: without `0 < n` the `S` field below says `1 = 1`. -/
theorem recProj_zero (dim rec : Nat) : recProj dim rec 0 = 1 := rfl

/-- The projector onto `|−⟩` at wire `q` — `H · P₁ · H`.  Built from shipped objects only; `A2`
    needs it because `|−⟩` is not a computational-basis state and `BaseUCom.proj` only speaks that
    basis. -/
noncomputable def minusProj (q dim : Nat) : Square dim :=
  uc_eval (BaseUCom.H q) * BaseUCom.proj q dim true * uc_eval (BaseUCom.H q)

/-! ## §4. `S` — THE SEMANTIC ACTION, ON THE CANONICAL PATH -/

/-- **`dj_S` — the record's `S` field.**  From `|0…0⟩`, the probability that all `n` record slots
    read `0` is `1` when `a = 0` and `0` when `a ≠ 0`.

    ∀-parametric in `dim` and `env` by the record's construction — `GadgetSpec.S_holds` quantifies
    over both, so this is never a claim at one size.

    ⚠ The claim is about `C`, the LOWERING of `djProg` — `GadgetSpec.S_holds` supplies `C` only
    together with the equation `(elabAt …).toBaseCom … = some C`, so the circuit cannot be
    decoration.  Both branches are stated in ONE equation on purpose: an implementation that got
    the constant case right and the balanced case wrong satisfies neither half of a split spec
    without it being visible.

    ⚠⚠ **THE BAND MOVED 2026-08-17 — `djRec env` ⟶ `djRecBase env`.**  The claim is unchanged in
    content ("the `n` record slots read `0`"); the slots are now the wires `[rec+n, rec+2n)`.
    Leaving `djRec env` here would have made the field FALSE-BY-ALIASING in the worst way: with
    `W4` the wires `[rec, rec+n)` are untouched padding, so the old statement would read `1`
    unconditionally and the `a ≠ 0` branch would be refutable at every environment. -/
def dj_S (dim : Nat) (env : VarEnv) (C : BaseCom dim) : Prop :=
  probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env) (djN env)
    = if djA env = 0 then 1 else 0

/-! ## §5. `A` — ANCILLA CLEANLINESS.  MANDATORY, NEVER FOLDED INTO `S`, AND HONEST -/

/-- **`dj_A` — the record's `A` field.  THREE clauses, and the third is the honesty.**

    * `A1` — every INPUT wire `i < n` is returned to `|0⟩`.  ★ A REAL cleanliness claim, and one
      `SPECS.md` §1 does not make: `Circ.mzInto q c` measures INTO the slot and RESETS
      (`measure q c ⨾ cif c (X q)`), so after the read loop the whole input band is `|0⟩` again.
    * `A2` — the TARGET wire `n` is returned in the known state `|−⟩`.
    * `A3` — ⚠ **AND IT IS NOT `|0⟩`.**  `SPECS.md` §1 says the target is "stated honestly rather
      than claimed clean"; `A3` is what makes that statement REFUTABLE instead of rhetorical.  A
      later hand that "tidies" `A` into a cleanliness claim has to delete `A3` to do it, and
      deleting a field is visible.  ⚠ **HONESTY ABOUT `A3` — recorded 2026-08-14 (lane ATTACK:DJ):**
      `A3` is NOT an independent guard.  Given `A2` and `Tr ρ = 1`, `Tr (P₀ ρ P₀ᴴ) = 1/2 ≠ 1`, so
      `A3` follows.  It is kept because its documentary role is real (a later hand must DELETE a
      field to weaken `A`, which is visible) — but a reviewer must not count it as a third
      independent clause.  ★ `A1` and `A2` ARE independent of `S`: `S` constrains only the RECORD
      band, so a program returning garbage on the input band and on the target satisfies `S` and
      fails both.  That is `A`'s claim to its own category here, and it survives the probe.

    Support-in-the-eigenspace (`P ρ Pᴴ = ρ`) rather than a partial trace: a state supported in the
    range of `P ⊗ I` for a rank-one `P` on one wire IS that wire's pure state tensored with the
    rest, so this is the product-state claim without needing a tensor decomposition.

    ⚠ Vacuity: `∀ C, lowering = some C → …` is vacuous where the lowering is `none`.  It is not
    vacuous at a `W`-admitted point, because `GadgetSpec.lowers` (a MANDATORY field) says the
    lowering is `some` there.  This is exactly the dependence the record was built to force. -/
def dj_A (dim : Nat) (env : VarEnv) : Prop :=
  ∀ C : BaseCom dim,
    (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C →
      (∀ i, i < djN env →
          BaseUCom.proj i dim false * c_eval C (pureOf dim (fun _ => false))
            * (BaseUCom.proj i dim false)ᴴ = c_eval C (pureOf dim (fun _ => false)))
      ∧ minusProj (djN env) dim * c_eval C (pureOf dim (fun _ => false))
          * (minusProj (djN env) dim)ᴴ = c_eval C (pureOf dim (fun _ => false))
      ∧ BaseUCom.proj (djN env) dim false * c_eval C (pureOf dim (fun _ => false))
          * (BaseUCom.proj (djN env) dim false)ᴴ ≠ c_eval C (pureOf dim (fun _ => false))

/-! ## §6. `R` — RESOURCE.  AN INDEPENDENT PATH; IT DOES NOT ELABORATE

⚠ Nothing in this section mentions `BaseCom`, `c_eval` or a matrix, and nothing in §4/§5 mentions
`Cost`.  The two paths share the PROGRAM and nothing else — that is the norm's rule 4, made
structural.

⚠ AND `R` DOES NOT GO THROUGH `elabAt`.  `Circ.instantiate` unrolls every loop at the environment,
so an R-claim routed through it is a measurement at one size.  The entry point is `Circ.pevalAt`,
which inlines the `call` and leaves the loops symbolic (`GateLang.lean:507`). -/

/-- Compile-time-known parameters for costing.  ⚠ EMPTY, and it must stay that way: the oracle's
    `ite (testBit a i)` reads the LOOP BINDER `i`, which `Circ.peval1` never adds to `known`
    (`GateLang.lean:483`), so the branch stays symbolic as a `CostExpr.iteE` no matter what is put
    here.  Putting `n` here would be worse than useless — it would fix the size. -/
def dj_rknown : VarEnv := []

/-- Call-inlining fuel for `pevalAt`.  Unrelated to `djFuel`: that one elaborates, this one does
    not.  `8` is checked sufficient by the `#guard` in §10 (`costSym` is `none` on a `.call`). -/
def dj_rfuel : Nat := 8

/-- The number of set bits of `a` BELOW `n` — the oracle's own gate count, now that the oracle is
    a definition rather than a parameter. -/
def popCountBelow (n a : Nat) : Nat := ((List.range n).filter (fun i => a.testBit i)).length

/-- **THE CLOSED-FORM COST.**  `2n+1` H + `1` X + `popCount` CX + `n` fixup Cliffords, and `n`
    measurements.  ⚠ See the header delta table: `SPECS.md` §1's `2n+2` H is wrong and its X count
    omits the `mzRecord` fixup entirely.

    ⚠⚠ **`meas := n` IS THE COST MODEL'S COUNT, NOT THE LOWERED PROGRAM'S — recorded 2026-08-14
    (lane ATTACK:DJ).**  `Circ.mzInto q c` is `measure q c ⨾ cif c (X q)`, i.e. TWO measurement
    events per input wire: `Circ.costSymN` prices
    `.measure` at `meas := 1` and prices `.cif` at the cost of its BODY ONLY
    (`CostSym.lean:118`), while `Circ.toBaseCom` lowers `cif c b` to `Com.meas c b cskip`
    (`GateLangLower.lean:23`), a real measurement.  So the `S`-path lowering of this program
    contains `2n` `Com.meas` nodes and the `R`-path reports `meas = n`.
    ★ The `R` line as STATED is exactly right — `dj_R_count` is an equation about `Circ.costSym`'s
    output and that equation is true — but it may NOT be read as "the program measures `n` times".
    The discrepancy is in the shipped `costSymN`, which is frozen (`FormalRV/`), so it is recorded
    here rather than repaired.  This is the one place where the two independent paths of the norm
    disagree about the same program, and the norm's own rule is that the disagreement is stated. -/
-- ★★ `cliff` FELL FROM `4n + 2 + popCount` TO `3n + 2 + popCount` — EXACTLY ONE CLIFFORD PER
-- RELEASED QUBIT, and it is the record migration measured.  The release was `Circ.mzRecord i (rec+i)`,
-- whose `CX i (rec+i)` COPIED the outcome to a durable wire; that copy existed only because
-- `Circ.toBaseCom` discarded `measure`'s record index.  The measurement now writes `rec+i` itself,
-- so the cell is `Circ.mzInto` and the copy is gone.  Re-measured, not adjusted to fit.
def djCost (n a : Nat) : Cost := { cliff := 3 * n + 2 + popCountBelow n a, meas := n }

/-- **`dj_R_count` — the record's `R_count` field.**

    ★ NO SIDE CONDITION.  The identity holds at EVERY environment and EVERY array environment,
    including the `W`-excluded ones — a resource claim does not need the semantic preconditions,
    and saying so is what makes `R` an independent path rather than a corollary of `S`.

    Composed with `GadgetSpec.R_holds_at_every_env` this yields `Circ.costN? 0 env' aenv' (pevalAt
    …) = some (djCost …)` for all `env'`, `aenv'` — the ∀-parametric reading. -/
def dj_R_count (ce : CostExpr) : Prop :=
  ∀ (env : VarEnv) (aenv : ArrEnv), ce.eval env aenv = djCost (djN env) (djA env)

/-- **`dj_R_depth` — the record's `R_depth` field.  A PARALLELISM CLAIM, and it is sharp.**

    The gate count is `4n + 2 + p` operations but the depth is `p + 5` — INDEPENDENT of `n`.  That
    gap IS the obligation (`SPEC_NORM.md` §4): the `H` layers and the two readout layers each act on
    pairwise-disjoint wires and collapse to one layer each, while the oracle's `p` CNOTs all share
    the target wire `n` and cannot collapse at all.

    ⚠ The `p = 0` case is a DIFFERENT number (`4`, not `5`), because with no CNOT the target wire
    never gates an input wire and one layer disappears.  Folding the two cases into a single
    formula would be false; `SPECS.md` §1's `4 + depth(U_f) + 1` does exactly that.

    ⚠⚠ **THIS FIELD WAS `p + 6` / `5` AND THAT CLAIM IS NOW FALSE.**  It is not weakened here, it is
    CORRECTED: the readout cell is `Circ.mzInto i ((rec+n)+i)` — `measure i ((rec+n)+i) ⨾ cif ((rec+n)+i) (X i)`
    — which lowers to TWO operations on `{i, rec+i}`, where `Circ.mzRecord` lowered to three
    (collapse, `CX` copy, reset).  The band contributes exactly one layer fewer.  Re-measured by the
    §R `#guard` at twelve parameter points and proved at abstract `n`, `a`, `rec` by `dj_depth_eq`.

    ⚠ **AND THE `∃ sups` CLAUSE IS NOT DECORATION.**  `Layering.supportsOf` is `(opSupports …).getD
    []` (`Layering.lean:135`), so an un-inlined `call` makes `circDepth` report `0` — a depth claim
    about a program that was never analysed.  `§9` compiles that fact.  `dj_rfuel` is what
    discharges the clause, and stating it here is what stops the depth line being vacuous.

    Hypotheses are `W1` and `W4` — the two clauses the VALUE depends on (`W4` because a record wire
    aliasing the data band changes the schedule).  `W2`/`W3`/`W5` are irrelevant to depth and are
    deliberately not assumed. -/
def dj_R_depth : Prop :=
  ∀ env : VarEnv, 0 < djN env → djN env < djRec env →
    (∃ sups, opSupports env [] 0 [] []
        (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg) = some sups)
    ∧ circDepth env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
        = (if popCountBelow (djN env) (djA env) = 0 then 4
           else popCountBelow (djN env) (djA env) + 5)


/-! ## §7. `N` — NON-VACUITY.  A STATE IT MOVES, AND A CONFIGURATION WHERE IT IS FALSE -/

/-- The balanced demo: `n = 3`, `a = 1` (`f(x) = x₀`), records at `4`.  `FormalRV/QParamSpec/DJ.lean:28`. -/
def djEnvBalanced : VarEnv := [("n", 3), ("a", 1), ("rec", 4)]
/-- The constant demo: `n = 3`, `a = 0` (`f ≡ 0`), records at `4`.  `FormalRV/QParamSpec/DJ.lean:30`. -/
def djEnvConstant : VarEnv := [("n", 3), ("a", 0), ("rec", 4)]

/-- **`dj_N_moves` — the record's `N_moves` field.  MAXIMAL SEPARATION, WITNESSED.**

    Not "the state changes" — the two demo environments are driven to the two ENDPOINTS of the
    probability interval by the same circuit, differing only in the parameter `a`.  An `∃`, so it
    cannot be discharged by a tautology; and it names both lowerings, so it cannot be discharged
    without the circuit.

    ⚠ **STRENGTHENED 2026-08-14 (lane ATTACK:DJ) — THE `CB ≠ CC` CONJUNCT.**  As drafted, the two
    probability clauses were EXACTLY `dj_S 8 djEnvBalanced CB` and `dj_S 8 djEnvConstant CC`
    unfolded (`djRecBase = 7`, `djN = 3`, `djA = 1` resp. `0`), and `dj_W 10` holds at BOTH environments
    (`dj_W_is_satisfiable`, §7).  So the whole field followed from `lowers` + `S_holds` by
    instantiation: `N_moves` was an INSTANCE of `S`, not a guard on it, and a lane that had already
    discharged `S` got `N` for free.  The added conjunct is not derivable from `S` at any
    environment: it says the parameter `a` is LIVE IN THE CIRCUIT — that the two demos are two
    different lowered programs, rather than one program whose spec RHS happens to branch on `a`.
    That is the failure `N` exists to catch: a spec whose `if djA env = 0` is decided by the
    STATEMENT instead of by the gates. -/
def dj_N_moves : Prop :=
  ∃ CB CC : BaseCom 10,
      (elabAt djGenv [] (djFuel djEnvBalanced) djEnvBalanced djProg).toBaseCom [] 10 djEnvBalanced 0
        = some CB
    ∧ (elabAt djGenv [] (djFuel djEnvConstant) djEnvConstant djProg).toBaseCom [] 10 djEnvConstant 0
        = some CC
    ∧ probAllRecordsZero 10 (c_eval CB (pureOf 10 (fun _ => false))) 7 3 = 0
    ∧ probAllRecordsZero 10 (c_eval CC (pureOf 10 (fun _ => false))) 7 3 = 1
    -- ★ NOT implied by `S`: the two demos are DIFFERENT lowered programs.  `#guard` (§10) already
    -- pinned the two ELABORATES apart; this lifts that to the `BaseCom` the spec actually speaks of.
    ∧ CB ≠ CC

/-- ⚠ **THE NAMED FALSIFYING CONFIGURATION.**  `n = 1`, `a = 2`, `rec = 2`, at `dim = 4`.

    `a ≠ 0`, so `dj_S` demands probability `0`.  But `2 = 2¹`, so bit `0` of `a` is CLEAR and the
    oracle loop — which reads only bits below `n` — emits NO CNOT at all: the elaborated program is
    `H(0) ⨾ X(1) ⨾ H(1) ⨾ H(0) ⨾ measure 0 -> c[0] ⨾ when c[0]: X(0)`, whose record reads `0` with
    probability `1`.  So the claim is FALSE there, and `N_refuted` says so.
    ⚠ The record slot `c[0]` is wire `rec + n = 3`, NOT wire `2` — see `djRecBase`.

    ★ ATTRIBUTABLE: `djEnvOverflow_violates_exactly_W5` below shows `W1`–`W4` all HOLD at this
    configuration.  The falsification is caused by exactly one missing clause — which is what a
    negative control has to demonstrate to be worth anything. -/
def djEnvOverflow : VarEnv := [("n", 1), ("a", 2), ("rec", 2)]

/-- **`dj_N_false_at` — the record's `N_false_at` field.**  `dj_S` itself, at `djEnvOverflow`.

    Not vacuous-by-`none`: `§10` `#guard`s that the lowering at this configuration IS `some`. -/
def dj_N_false_at : Prop :=
  ∀ C : BaseCom 4,
    (elabAt djGenv [] (djFuel djEnvOverflow) djEnvOverflow djProg).toBaseCom [] 4 djEnvOverflow 0
        = some C →
      dj_S 4 djEnvOverflow C

/-- **PROVED — the three parameters really are what the name says.** -/
theorem djEnvOverflow_params :
    djN djEnvOverflow = 1 ∧ djA djEnvOverflow = 2 ∧ djRec djEnvOverflow = 2 := ⟨rfl, rfl, rfl⟩

/-- **PROVED — and so are the two demo environments'.** -/
theorem djEnvBalanced_params :
    djN djEnvBalanced = 3 ∧ djA djEnvBalanced = 1 ∧ djRec djEnvBalanced = 4 := ⟨rfl, rfl, rfl⟩

/-- **PROVED.** -/
theorem djEnvConstant_params :
    djN djEnvConstant = 3 ∧ djA djEnvConstant = 0 ∧ djRec djEnvConstant = 4 := ⟨rfl, rfl, rfl⟩

/-- ⚠★★★★★ **THE POSITIVE CONTROL — `dj_W` IS SATISFIABLE, AND AT THE TWO `N` WITNESSES.**

    ★ **ADDED 2026-08-14 (lane ATTACK:DJ); IT WAS MISSING.**  Every obligation in `DJObligations`
    is guarded by `dj_W dim env →`.  If the five-clause conjunction were unsatisfiable, ALL of them
    — `lowers`, `S_holds`, `A_holds`, `loopsLive`, `loopsLiveSource` — would be VACUOUSLY TRUE, and
    `djSpec` would assemble a `GadgetSpec` whose every semantic field is content-free.  This repo
    has shipped exactly that failure before (an obligation whose hypothesis could never be met, read
    as proved), and the draft of this file carried only the NEGATIVE control
    (`djEnvOverflow_violates_exactly_W5`, which by design does NOT satisfy `W`).  A negative control
    without a positive one cannot distinguish "the precondition is sharp" from "the precondition is
    empty".

    ⚠ Note this is an INHABITATION check at one point and is deliberately not the claim: `dj_W` is
    ∀-quantified in the record and satisfiable at every `n ≥ 1`, `rec > n`, `dim ≥ rec + 2n`,
    `a < 2ⁿ`.  What it rules out is the one thing an ∀-statement cannot rule out about itself.

    ⚠ **`dim` MOVED FROM `8` TO `10` — 2026-08-17, and it is not a fudge.**  At `n = 3, rec = 4`
    the device is `rec + n = 7` qubits plus `n = 3` record wires, i.e. `10`.  While the records
    sat at `[4,7)` the program fitted in `8`; they sit at `[7,10)` now, so `W3` (the record band
    FITS) is false at `8`.  Same environments, same program, the width the layout actually needs. -/
theorem dj_W_is_satisfiable : dj_W 10 djEnvBalanced ∧ dj_W 10 djEnvConstant := by
  constructor
  · show 0 < 3 ∧ 3 + 1 ≤ 10 ∧ 4 + 3 + 3 ≤ 10 ∧ 3 < 4 ∧ 1 < 2 ^ 3
    norm_num
  · show 0 < 3 ∧ 3 + 1 ≤ 10 ∧ 4 + 3 + 3 ≤ 10 ∧ 3 < 4 ∧ 0 < 2 ^ 3
    norm_num

/-- **★★★★ PROVED — THE NEGATIVE CONTROL IS ATTRIBUTABLE.**  At `djEnvOverflow` the first four
    `W` clauses HOLD and only `W5` fails.  So `§7`'s falsification is caused by the absence of
    `a < 2ⁿ` and by nothing else — the property `negative-control-must-be-attributable` demands and
    that a config failing three clauses at once cannot supply. -/
theorem djEnvOverflow_violates_exactly_W5 :
    0 < djN djEnvOverflow
    ∧ djN djEnvOverflow + 1 ≤ 4
    ∧ djRecBase djEnvOverflow + djN djEnvOverflow ≤ 4
    ∧ djN djEnvOverflow < djRec djEnvOverflow
    ∧ ¬ (djA djEnvOverflow < 2 ^ djN djEnvOverflow) := by
  obtain ⟨hn, ha, hr⟩ := djEnvOverflow_params
  simp only [djRecBase, hn, ha, hr]
  norm_num

/-- ★★★★★ **THE NEGATIVE CONTROL IS ABOUT `dj_W` ITSELF — ADDED 2026-08-19.**

    ⚠ `djEnvOverflow_violates_exactly_W5` above restates the five clauses BY HAND and never
    mentions `dj_W`.  That was survivable while `dj_W` was written in this file three screens
    higher; it is not survivable now that `dj_W` is the parse of a `.prog` line, because the
    control would keep compiling verbatim while the parsed precondition said something else
    entirely — `a-control-asserting-refused-is-not-a-control`, in its silent form.

    This corollary is the tie: it derives the refutation OF THE PARSED OBJECT from the
    hand-written clause list, through `dj_W_eq`.  Edit the `.prog` line and this breaks. -/
theorem djEnvOverflow_violates_dj_W : ¬ dj_W 4 djEnvOverflow := by
  intro h
  obtain ⟨_, _, _, _, ha⟩ := (dj_W_eq 4 djEnvOverflow).mp h
  exact djEnvOverflow_violates_exactly_W5.2.2.2.2 ha

/-- **★★★★ PROVED — AND THE MECHANISM IS THE PROMISE FAILING.**  At `n = 1, a = 2` the function
    `f_a` is identically zero, i.e. CONSTANT, although `a ≠ 0`.  This is `§1`'s balanced half being
    false without `W5`, and it is the reason `dj_S` is false at `djEnvOverflow`. -/
theorem djF_overflow_is_constant (x : Nat) : djF 1 2 x = false := by
  show xor (Nat.testBit 2 0 && x.testBit 0) (djF 0 2 x) = false
  simp [djF]

/-! ## §8. ★★★★★★ THE RECORD — every field, and the eight obligations that remain -/

/-- **THE OBLIGATION BUNDLE.**  One field per PROOF field of `GadgetSpec`, plus the ONE this lane
    adds (`§9`'s `loopsLiveSource` repair).  Nothing else.  ⚠ The draft of this docstring said
    "plus the TWO … and `§1`'s promise"; the promise field was deleted when `dj_promise` was proved
    (see the note at the end of this structure), so the count was stale by one.  Corrected
    2026-08-14 (lane ATTACK:DJ): NINE fields, and §11's ledger agrees.

    ⚠ Read this structure as the honest ledger of what is NOT proved.  It is not a convenience: it
    is the list a reviewer must be shown discharged before `djSpec` denotes anything. -/
structure DJObligations : Prop where
  /-- `GadgetSpec.lowers` — the program LOWERS at every `W`-admitted point, and does ≥ 1 operation. -/
  lowers : ∀ (dim : Nat) (env : VarEnv), dj_W dim env →
    ∃ C : BaseCom dim,
      (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C ∧ 0 < comOps C
  /-- `GadgetSpec.loopsLive`.  ⚠ SEE `§9`: as the record states it, this field is VACUOUS. -/
  loopsLive : ∀ (dim : Nat) (env : VarEnv), dj_W dim env →
    loopsRun [] env (elabAt djGenv [] (djFuel env) env djProg) = true
  /-- ★ **THE REPAIR, AND IT IS AN EXTRA OBLIGATION THIS LANE TAKES ON.**  The loop-liveness guard
      on the SOURCE program, where the loops still exist.  `§9` proves the record's own field
      cannot do this job.

      ⚠ **AND THE REPAIR IS PARTIAL — recorded 2026-08-14 (lane ATTACK:DJ).**  `loopsRun`
      (`Norm.lean:89`) has no `.call` arm, so it falls through to `| _, _ => true`: this field sees
      the THREE loops of `djProg` and is BLIND to `djOracle`'s own `forRange i ∈ [0, n)`
      (`Oracles.lean:73`), which lives behind `gc "djOracle"`.  It is `W1` (`0 < n`) that actually
      excludes the oracle's zero-trip point, not this field.  Stated rather than implied, because a
      guard whose coverage is smaller than it looks is how a zero-trip loop got through here before.
      (`SPECS.md` D3 records the same `.call` blindness for §5; it is a property of `loopsRun`, not
      of this program.) -/
  loopsLiveSource : ∀ (dim : Nat) (env : VarEnv), dj_W dim env → loopsRun [] env djProg = true
  /-- `GadgetSpec.S_holds` — §4, at every `W`-admitted point, on the program's own lowering. -/
  S_holds : ∀ (dim : Nat) (env : VarEnv), dj_W dim env → ∀ C : BaseCom dim,
    (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C → dj_S dim env C
  /-- `GadgetSpec.A_holds` — §5, all three clauses including the not-clean one. -/
  A_holds : ∀ (dim : Nat) (env : VarEnv), dj_W dim env → dj_A dim env
  /-- `GadgetSpec.R_holds` — the symbolic cost exists and is the closed form of §6. -/
  R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg) = some ce ∧ dj_R_count ce
  /-- `GadgetSpec.R_depth_holds` — §6's parallelism claim, with its own non-vacuity clause. -/
  R_depth_holds : dj_R_depth
  /-- `GadgetSpec.N_moves_holds` — §7's maximal separation. -/
  N_moves_holds : dj_N_moves
  /-- `GadgetSpec.N_refuted` — §7's configuration really is one where the spec is FALSE. -/
  N_refuted : ¬ dj_N_false_at
  -- ★ THERE IS NO `promise` FIELD.  The bridge from `W` to the Deutsch–Jozsa PROBLEM — without
  -- which `dj_S` is a true statement about a circuit that might not be solving DJ at all — was a
  -- field here in the first draft.  It is now `dj_promise` (§1), PROVED, so it is a hypothesis of
  -- nothing.  ⚠ Removing a discharged obligation is the only kind of shrinkage this ledger allows.

/-- **★★★★★★ THE DELIVERABLE.**  `FormalRV/QParamSpec/SPECS.md` §1, as an inhabitant of the spec record —
    modulo exactly the obligations listed above, and nothing else.

    Every one of the five categories is a FIELD here.  Delete any line and this does not compile;
    that is the whole point of turning prose into a record. -/
def djSpec (h : DJObligations) : GadgetSpec where
  name       := "dj"
  prog       := djProg
  genv       := djGenv
  aenv       := []
  fuel       := djFuel
  W          := dj_W
  S          := dj_S
  lowers     := h.lowers
  loopsLive  := h.loopsLive
  S_holds    := h.S_holds
  A          := dj_A
  A_holds    := h.A_holds
  rknown     := dj_rknown
  rfuel      := dj_rfuel
  R_count    := dj_R_count
  R_holds    := h.R_holds
  R_depth    := dj_R_depth
  R_depth_holds := h.R_depth_holds
  N_moves    := dj_N_moves
  N_moves_holds := h.N_moves_holds
  N_false_at := dj_N_false_at
  N_refuted  := h.N_refuted

/-- **PROVED — THE SPEC CARRIES *THIS* CIRCUIT.**  By `rfl`, so no restatement can drift. -/
theorem djSpec_prog (h : DJObligations) : (djSpec h).prog = FormalRV.QParamSpec.Programs.dj := rfl

/-- **PROVED — AND *THIS* ORACLE.**  `genv` is a field, so the oracle is part of the spec rather
    than an assumption about an unnamed environment. -/
theorem djSpec_genv (h : DJObligations) : (djSpec h).genv = FormalRV.QParamSpec.Oracles.exerciseGadgets := rfl

/-- **PROVED — THE PAYOFF, FOR FREE.**  `GadgetSpec.S_on_the_circuit` applies verbatim: at every
    `W`-admitted point the elaboration of `FormalRV.QParamSpec.Programs.dj` lowers, does at least one
    operation, and satisfies `dj_S`.  No extra hypothesis, no second statement of the spec. -/
theorem djSpec_S_on_the_circuit (h : DJObligations) (dim : Nat) (env : VarEnv)
    (hw : dj_W dim env) :
    ∃ C : BaseCom dim,
      (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C
        ∧ 0 < comOps C ∧ dj_S dim env C :=
  GadgetSpec.S_on_the_circuit (djSpec h) dim env hw

/-- **PROVED — AND THE `R` LINE IS ∀-PARAMETRIC, ALSO FOR FREE.**  One symbolic expression, and it
    computes the concrete count at EVERY environment. -/
theorem djSpec_R_at_every_env (h : DJObligations) :
    ∃ ce : CostExpr, dj_R_count ce ∧
      ∀ (env' : VarEnv) (aenv' : ArrEnv),
        Circ.costN? 0 env' aenv' (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
          = some (ce.eval env' aenv') :=
  GadgetSpec.R_holds_at_every_env (djSpec h)

/-- ★★★★★★ **THE PROGRAM DECIDES DEUTSCH–JOZSA — and this is the line §1 is FOR.**

    ★ **ADDED 2026-08-14 (lane ATTACK:DJ); IT WAS MISSING.**  The draft had `dj_S` ("the record band
    reads all-zero with probability `1` iff `djA env = 0`") and, separately, `dj_promise` ("`f_a` is
    constant iff `a = 0`"), and asserted IN PROSE that the two together identify the decision
    problem.  Prose is what this whole file exists to eliminate: nothing compiled connected them, so
    `dj_S` was a true statement about a NUMBER `a` and the words "Deutsch–Jozsa" appeared in no
    obligation.  Composing them is the whole algorithm and it is one `↔`:

        the record band reads all-zero  ⟺  `f_a` is CONSTANT

    with ONE oracle query, at every `W`-admitted parameter point, on the program's own lowering.
    ⚠ It is a corollary of `DJObligations`, not a discharge of it: nothing here is proved about the
    circuit that `S_holds` did not already assert.  What it adds is that the assertion is ABOUT
    Deutsch–Jozsa — `W5` and `W1` are consumed here, by `dj_promise`, and not only by `S`. -/
theorem dj_decides_constancy (h : DJObligations) (dim : Nat) (env : VarEnv) (hw : dj_W dim env)
    (C : BaseCom dim)
    (hC : (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C) :
    probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env) (djN env) = 1
      ↔ (∀ x, djF (djN env) (djA env) x = false) := by
  have hw1 : 0 < djN env := hw.1
  have hw5 : djA env < 2 ^ djN env := hw.2.2.2.2
  have hS : probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env)
        (djN env)
      = if djA env = 0 then 1 else 0 :=
    h.S_holds dim env hw C hC
  rw [hS, (dj_promise (djN env) (djA env) hw1 hw5).1]
  by_cases h0 : djA env = 0 <;> simp [h0]

/-! ## §9. ⚠⚠ TWO VACUITY FINDINGS, AS COMPILED FACTS

Both are about GUARDS that do not guard.  Neither is repairable from `FormalRV/QParamSpec/DJ.lean`; both
are stated here so they cannot close by assertion. -/

/-- The zero-trip environment: `n = 0`, `a = 1`, records at `4`. -/
def djEnvZero : VarEnv := [("n", 0), ("a", 1), ("rec", 4)]

/-- ⚠⚠ **FINDING 1 — `GadgetSpec.loopsLive` IS VACUOUS AS THE RECORD STATES IT.**

    `Norm.lean:154` applies `loopsRun` to `elabAt genv aenv (fuel env) env prog`.  But `elabAt` IS
    `Circ.instantiate` (`Elab.lean:95`), which UNROLLS every `forRange` into a `.seq` chain
    (`GateLang.lean:1261`).  The elaborated term therefore contains no loop constructor at all, and
    `loopsRun`'s catch-all arm returns `true` — at every environment, for every program, including
    the zero-trip ones the field exists to exclude.

    Below: at `n = 0` the field's own test PASSES on the elaborated term and FAILS on the source.
    `DJObligations.loopsLiveSource` is this lane's repair; the record's field should be moved onto
    `prog` (a one-token change in `Norm.lean`, which is another lane's file). -/
theorem loopsLive_is_vacuous_on_the_elaborated_term :
    loopsRun [] djEnvZero (elabAt djGenv [] (djFuel djEnvZero) djEnvZero djProg) = true
      ∧ loopsRun [] djEnvZero djProg = false :=
  ⟨rfl, rfl⟩

/-- ⚠ **AND THE ZERO-TRIP POINT IS A REAL DEGENERACY, NOT AN ASSUMED ONE.**  At `n = 0` the whole
    Deutsch–Jozsa program elaborates to two gates on wire `0` and performs NO measurement — so
    there is no record band, and `S`'s "all `n` records read `0`" is a claim about the empty set,
    which `recProj_zero` reports as `1` unconditionally.  ★ That is why `n = 0` is listed as a
    VACUITY and not as `SPECS.md` §1's falsifying configuration. -/
theorem djEnvZero_is_a_real_degeneracy :
    Circ.cost djEnvZero [] (elabAt djGenv [] (djFuel djEnvZero) djEnvZero djProg)
      = { cliff := 2 } := rfl

/-- ⚠⚠ **FINDING 2 — THE SHIPPED DEPTH MODEL REPORTS `0` ON AN UN-INLINED PROGRAM.**

    `Layering.supportsOf` ends in `.getD []` (`Layering.lean:135-136`), and `opSupports` is `none`
    on a `.call`.  So `circDepth` of any program with an unresolved call is `0` — a depth claim
    that passes for a circuit nobody analysed.  This is the same `.getD` failure mode the repo
    already removed once, from `Circ.toBaseCom!` (`GateLangLower.lean:174`).

    `dj_R_depth`'s `∃ sups` clause is what closes it here. -/
theorem circDepth_is_vacuous_on_an_uninlined_call :
    opSupports djEnvBalanced [] 0 [] [] djProg = none
      ∧ circDepth djEnvBalanced [] djProg = 0 :=
  ⟨rfl, rfl⟩

/-! ## §10. `#guard` SANITY CHECKS — small scale, untrusted evaluator, NEVER the claim

`SPEC_NORM.md` rule 1 and the project rule: instantiation is a sanity check.  Each of these pins a
number the ∀-parametric statement above predicts; a divergence means the closed form is wrong. -/

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

private def djPeval : Circ := Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg
private def djElab (env : VarEnv) : Circ := elabAt djGenv [] (djFuel env) env djProg
private def envAt (n a rec : Nat) : VarEnv := [("n", n), ("a", a), ("rec", rec)]

-- ★ §1's promise, at small scale.  ⚠ A SANITY CHECK ON A PROVED THEOREM, not the claim: `djF_balanced`
-- is ∀-parametric and these are eight points of it.  They exist so that a later edit to `djF` that
-- breaks the modelling (rather than the arithmetic) is caught — the theorem would still be true of
-- the changed function.
#guard rep "promise: balanced count = 2^(n-1) at every 0 < a < 2^n, n ≤ 4"
  ([1,2,3,4].all (fun n =>
    (List.range (2 ^ n)).all (fun a =>
      a == 0 || ((List.range (2 ^ n)).filter (fun x => djF n a x)).length == 2 ^ (n - 1))))
#guard rep "promise: a = 0 is constant, n ≤ 5"
  ([0,1,2,3,4,5].all (fun n => (List.range (2 ^ n)).all (fun x => ! djF n 0 x)))
-- ⚠ …AND WITHOUT `W5` IT IS FALSE.  `n = 1, a = 2`: nonzero secret, zero-count fibre, i.e. CONSTANT.
#guard rep "promise: FAILS at n = 1, a = 2 (the W5 violation)"
  (((List.range 2).filter (fun x => djF 1 2 x)).length == 0)

-- `dj_rfuel` really does inline the call: `costSym` is `none` on a `.call`.
#guard rep "R: pevalAt at dj_rfuel is call-free" (Circ.costSym djPeval).isSome

-- `dj_R_count`, at eight parameter points.
#guard rep "R count = djCost"
  ([(1,1),(2,1),(3,1),(3,7),(4,13),(5,0),(6,63),(0,1)].all
    (fun p => Circ.cost (envAt p.1 p.2 (p.1+1)) [] djPeval == djCost p.1 p.2))

-- ★ and the ELABORATED program agrees with the R-path object, at every one of them: the two paths
-- share only the program, and this is the check that they have not drifted apart.
#guard rep "R: pevalAt cost = elabAt cost"
  ([(1,1),(2,1),(3,1),(3,7),(4,13),(5,0),(6,63)].all
    (fun p => Circ.cost (envAt p.1 p.2 (p.1+1)) [] djPeval
              == Circ.cost (envAt p.1 p.2 (p.1+1)) [] (djElab (envAt p.1 p.2 (p.1+1)))))

-- `dj_R_depth`, at twelve parameter points, INCLUDING both branches of the `p = 0` split.
-- ★★ ONE LAYER SHALLOWER THAN BEFORE (`p + 6` → `p + 5`, and `5` → `4` at `p = 0`), for the same
-- reason the Clifford count fell: the release no longer has a `CX` layer between the measurement
-- and the reset.  Re-measured at six points, not adjusted: popCount 0,1,3,6 ↦ depth 4,6,8,11.
#guard rep "R depth = p + 5 (p > 0) / 4 (p = 0)"
  ([(1,1),(2,1),(3,1),(3,7),(4,15),(3,0),(5,0),(4,5),(5,16),(6,63),(2,2),(1,0)].all
    (fun p =>
      circDepth (envAt p.1 p.2 (p.1+1)) [] djPeval
        == (if popCountBelow p.1 p.2 == 0 then 4 else popCountBelow p.1 p.2 + 5)))

-- ⚠ THE DEPTH IS BELOW THE GATE COUNT — the parallelism claim has content.
#guard rep "R: depth < gate count at n = 6"
  (circDepth (envAt 6 63 7) [] djPeval
    < (Circ.cost (envAt 6 63 7) [] djPeval).cliff + (Circ.cost (envAt 6 63 7) [] djPeval).meas)

-- `N` moves: the two demo instances are DIFFERENT circuits (the oracle parameter is live).
#guard rep "N: balanced instance ≠ constant instance" (djElab djEnvBalanced != djElab djEnvConstant)

-- `N` false at: the elaborated term is in `toBaseCom`'s DOMAIN at `djEnvOverflow`, so
-- `dj_N_false_at`'s `∀ C, … = some C → …` is not vacuous-by-`none`.
-- ⚠ `Circ.toBaseCom` is `noncomputable` (its `Rz` arm carries `Real.pi`), so it cannot be
-- `#guard`ed directly; `Circ.comReady` (`GateLangLower.lean:49`) is the computable domain test and
-- is exact for this program, which contains no quantum `ctrl` — the one case `comReady` admits and
-- `toBaseCom` can still refuse.
#guard rep "N: djEnvOverflow is in toBaseCom's domain" (djElab djEnvOverflow).comReady
-- … and the oracle there is EMPTY, which is why `S` fails: no CNOT, zero oracle cost.
#guard rep "N: djEnvOverflow oracle is empty" (popCountBelow 1 2 == 0)
#guard rep "N: djEnvOverflow has no CNOT from the oracle"
  ((Circ.cost djEnvOverflow [] (djElab djEnvOverflow)).cliff == 3 * 1 + 2)

-- ⚠⚠ `W4`, THE SECOND FALSIFYING CONFIGURATION — RESTATED 2026-08-17, AND THE OLD FORM WAS NOT A
-- CHECK.  It read "with the records aliasing the input band (`rec = 0`), `mzRecord` emits the
-- SELF-CONTROLLED CNOT `CX(0,0)`" and was an `#eval`, which cannot fail.  RE-MEASURED: the string
-- `CX(0, 0)` does not occur in `Circ.pretty (djElab (envAt 2 1 0))` at all — `splitOn` returns ONE
-- piece.  Two independent changes killed it: `Circ.mzInto` has no `CX` leg, and the record base is
-- `rec + n`, so `rec = 0` no longer puts a slot on wire `0`.
-- ★ WHAT `W4` EXCLUDES NOW, measured and stated as a `#guard`: at `rec = 0` record slot `0` is
-- wire `rec + n = n` — THE TARGET.  The readout would measure and reset the borrowed `|−⟩` wire,
-- and `A2` would be false.  Measured at `n = 2, rec = 0`: `measure(0) → c[2]` with `n = 2`.
#guard rep "W4: at rec = 0 record slot 0 IS the target wire n"
  (((Circ.pretty (djElab (envAt 2 1 0))).splitOn "measure(0) → c[2]").length == 2)
#guard rep "W4: and the old `CX(0, 0)` claim is DEAD — zero occurrences"
  (((Circ.pretty (djElab (envAt 2 1 0))).splitOn "CX(0, 0)").length == 1)
-- ★ …while a `W4`-admitted point puts the slots above everything: at `n = 2, rec = 3` the readout
-- is `measure(0) → c[5]` / `measure(1) → c[6]`, i.e. `[rec+n, rec+2n) = [5,7)`.
#guard rep "W4: at rec = 3, n = 2 the record band is [5,7)"
  (((Circ.pretty (djElab (envAt 2 1 3))).splitOn "measure(0) → c[5]").length == 2
    && ((Circ.pretty (djElab (envAt 2 1 3))).splitOn "measure(1) → c[6]").length == 2)

/-! ## §10b. VERIFIER GATE — every theorem this file STATES AS PROVED -/

#verify_clean FormalRV.Examples.DJ.Spec.djF_zero
#verify_clean FormalRV.Examples.DJ.Spec.djF_congr
#verify_clean FormalRV.Examples.DJ.Spec.djF_flip
#verify_clean FormalRV.Examples.DJ.Spec.djF_exists_set_bit
#verify_clean FormalRV.Examples.DJ.Spec.djF_balanced
#verify_clean FormalRV.Examples.DJ.Spec.dj_promise_balanced_holds
#verify_clean FormalRV.Examples.DJ.Spec.dj_promise
#verify_clean FormalRV.Examples.DJ.Spec.probAllRecordsZero_one
#verify_clean FormalRV.Examples.DJ.Spec.recProj_zero
#verify_clean FormalRV.Examples.DJ.Spec.djEnvOverflow_params
#verify_clean FormalRV.Examples.DJ.Spec.djEnvBalanced_params
#verify_clean FormalRV.Examples.DJ.Spec.djEnvConstant_params
#verify_clean FormalRV.Examples.DJ.Spec.dj_W_is_satisfiable
#verify_clean FormalRV.Examples.DJ.Spec.dj_decides_constancy
-- ★ the two that tie this file to `programs/DJ.prog`'s `spec program:` block
#verify_clean FormalRV.Examples.DJ.Spec.dj_W_eq
#verify_clean FormalRV.Examples.DJ.Spec.djEnvOverflow_violates_dj_W
#verify_clean FormalRV.Examples.DJ.Spec.djEnvOverflow_violates_exactly_W5
#verify_clean FormalRV.Examples.DJ.Spec.djF_overflow_is_constant

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §12. ★ THE PROOF LANE — obligations DISCHARGED

Every theorem here carries the EXACT type of the `DJObligations` field it is named after, so the
bundle can be assembled field-for-field with no restatement.  A field absent from this section is
NOT proved: there is no partial credit, and there is no `sorry` in this file.

⚠ Read §11's ledger item 8 first.  Discharging a field here moves it out of that ledger and
NOWHERE else; the four §8 payoff theorems stay statements about a hypothesis until the WHOLE
bundle is closed.
════════════════════════════════════════════════════════════════════════════════════════════ -/

/-- **★ DISCHARGED — `DJObligations.loopsLiveSource`.**

    Every loop of the SOURCE program has a positive trip count at a `W`-admitted point.  All three
    `forRange`s run `i ∈ [0, n)` and all three bodies are gate leaves, which `loopsRun` accepts
    unconditionally — so the entire content of this obligation is `W1`, and the proof consumes `W1`
    and nothing else.  ∀ `dim`, ∀ `env`.

    ⚠ This is the field §9's FINDING 1 shows the record's own `loopsLive` CANNOT supply: there the
    subject is the ELABORATE, whose `forRange`s have already been unrolled into `.seq` chains, so
    `loopsRun`'s catch-all returns `true` at every environment including the zero-trip ones.
    ⚠ And it is blind to the oracle's own loop (§11 item 7): `loopsRun` has no `.call` arm. -/
theorem dj_loopsLiveSource_holds (dim : Nat) (env : VarEnv) (hw : dj_W dim env) :
    loopsRun [] env djProg = true := by
  have hn : 0 < djN env := hw.1
  simp [djProg, FormalRV.QParamSpec.Programs.dj, FormalRV.QParamSpec.Programs.v, FormalRV.QParamSpec.Programs.n0,
    FormalRV.QParamSpec.Programs.gc, Circ.mzInto, loopsRun]
  exact hn


#verify_clean FormalRV.Examples.DJ.Spec.djSpec_prog
#verify_clean FormalRV.Examples.DJ.Spec.djSpec_genv
#verify_clean FormalRV.Examples.DJ.Spec.djSpec_S_on_the_circuit
#verify_clean FormalRV.Examples.DJ.Spec.djSpec_R_at_every_env
#verify_clean FormalRV.Examples.DJ.Spec.loopsLive_is_vacuous_on_the_elaborated_term
#verify_clean FormalRV.Examples.DJ.Spec.djEnvZero_is_a_real_degeneracy
#verify_clean FormalRV.Examples.DJ.Spec.circDepth_is_vacuous_on_an_uninlined_call

/-! ### §12.1 GROUNDNESS — the Layer-1 half of `lowers`, at ABSTRACT `n` and `a`

`GadgetSpec.lowers` asks for a `BaseCom`.  `Circ.toBaseCom` returns `none` on any surviving
`.call`, `.ite`, `forRange*` or `.inv`, so the FIRST thing `lowers` needs is that elaboration has
removed all four — which is exactly `FormalRV.QParam.isGround`.  Nothing below evaluates `n` or `a`:
the loops are handled by `isGround_unrollAsc` at an abstract trip count and the oracle's
compile-time `ite` by a case split on its predicate, so this is a ∀-width statement.
-/

/-- The oracle's definition, DOC-INSENSITIVELY.  ⚠ `GadgetDef` carries `doc : String`, so a
    `genv.find nm = some ⟨…⟩` equation is prose-sensitive and a docstring edit breaks the build.
    The `Defines` shape (`Ex2_Adder.lean:158-180`) is the one to use, and this is it. -/
theorem djOracle_defines :
    ∃ d : GadgetDef, djGenv.find "djOracle" = some d
      ∧ d.params = ["n", "a"]
      ∧ d.body = Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.ite (GPred.testBit (.var "a") (.var "i"))
            (Circ.CX (.var "i") (.var "n")) Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

/-- **★ THE ORACLE ELABORATES GROUND, ∀ `a`, ∀ `n`, ∀ fuel ≥ 2.**

    One `forRange` whose body is an `ite` ON THE BINDER — the shape `SPECS.md` §1, §2 and §4 share
    (DJ's oracle, Grover's X-mask, `unaryQROMSeg`'s leaf).  The `ite` is resolved AT ELABORATION,
    so each cell is either a ground `CX` or `skip`; `isGround_unrollAsc` then lifts that to the
    whole unrolling at an ABSTRACT trip count. -/
theorem djOracle_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE aE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt djGenv aenv (f + 4) env (Circ.call "djOracle" [nE, aE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := djOracle_defines
  -- ⚠ THE FUEL IS A SHAPE, `f + 4`, AND ALL FOUR LEVELS ARE FORCED: one for the `call`, one for
  -- the `forRange`, one for the `ite` in its body, and — the one that is easy to miss — ONE FOR
  -- THE LEAF.  At fuel `0` elaboration is the IDENTITY (`elab_fuel_zero`), so the cell would come
  -- back as `CX (var "i") …` with the binder UNLITERALISED, which `isGround` rejects.  Dropping
  -- the fourth level does not make this theorem harder to prove; it makes it FALSE.
  -- `f + 4` and `f + 1 + 1 + 1 + 1` are defeq but not syntactically equal and `rw` matches
  -- syntactically, so `show` is what re-associates them.
  show FormalRV.QParam.isGround
    (elabAt djGenv aenv (f + 1 + 1 + 1 + 1) env (Circ.call "djOracle" [nE, aE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM djGenv aenv (f + 1 + 1 + 1) env hfind [nE, aE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  -- the callee body, arguments literalised: the loop bound is now a `.lit`
  show FormalRV.QParam.isGround
    (elabAt djGenv aenv (f + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
        (Circ.ite (GPred.testBit (.lit (aE.eval env aenv)) (.var "i"))
          (Circ.CX (.var "i") (.lit (nE.eval env aenv))) Circ.skip))) = true
  rw [FormalRV.QParam.elab_forRange]
  -- ★ ABSTRACT TRIP COUNT — nothing here evaluates `n`
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  -- ★ ONE CELL: the compile-time branch RESOLVES, and both arms are ground
  rw [FormalRV.QParam.elab_ite]
  cases (GPred.testBit (GExpr.lit (aE.eval env aenv)) (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
  · simp only [Bool.false_eq_true, if_false, FormalRV.QParam.elab_skip]
    rfl
  · simp only [if_true, FormalRV.QParam.elab_CX]
    rfl


/-- An `H` layer over `[0, n)` elaborates ground, ∀ trip count, ∀ fuel ≥ 2.  Shared by DJ's two
    `H` bands and — verbatim in shape — by Grover's. -/
theorem hBand_elab_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt djGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  rw [FormalRV.QParam.elab_H]
  rfl

/-- **★ THE JOINT READOUT BAND ELABORATES GROUND**, ∀ trip count, ∀ fuel ≥ 5.

    `forRange i 0 n (mzInto (b+i) (base+i))` -- with `base` the unit's OWN record base, which
    for a program is its declared `q:` width -- is literally the last line of `dj`, the last of
    `grover`, and the whole body of `measurePhase` — the handoff's "single biggest shared missing
    object", at its Layer-1 half.  ⚠ FIVE fuel levels, and they are all forced: `forRange`, the
    `seq`, the `cif`, the `seq` inside it, and the leaf. -/
theorem recordBand_elab_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE recE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt djGenv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE (Circ.mzInto (.var "i") (recE.add (.var "i"))))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  -- ★ one step shorter than it was: `mzInto` has no `CX` layer, so the old
  --   `elab_seq ; elab_CX` pair inside the `cif` body is gone.
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
    FormalRV.QParam.elab_X]
  rfl

/-- **★★★★★ THE WHOLE DEUTSCH–JOZSA PROGRAM ELABORATES GROUND — ∀ `n`, ∀ `a`, ∀ `rec`, ∀ fuel ≥ 10.**

    This is the Layer-1 half of `DJObligations.lowers`: `Circ.toBaseCom` returns `none` on any
    surviving `.call`, `.ite`, `forRange*` or `.inv`, so without this there is no `BaseCom` for `S`
    to be about.  ⚠ Nothing here evaluates `n` or `a` — the three loops are handled at an abstract
    trip count and the oracle's compile-time branch by a case split, so it is a ∀-width statement
    and not a measurement at one size.

    ⚠ TEN fuel levels, and the bound is TIGHT in shape, not generous: five `.seq` nodes peel one
    level each, and the deepest component (the record band) then needs five of its own. -/
theorem djProg_elab_isGround (env : VarEnv) (f : Nat) :
    FormalRV.QParam.isGround (elabAt djGenv [] (f + 10) env djProg) = true := by
  show FormalRV.QParam.isGround
    (elabAt djGenv [] (f + 10) env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.X (.var "n") ⨾ Circ.H (.var "n")
        ⨾ Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))) = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  -- ⚠ `⨾` is `infixr:25` (`GateLang.lean:423`), so the `isGround` conjunction nests to the RIGHT.
  refine ⟨hBand_elab_isGround [] env (f + 7) _,
          ?_, ?_, djOracle_elab_isGround [] env (f + 2) _ _,
          hBand_elab_isGround [] env (f + 3) _,
          recordBand_elab_isGround [] env f _ _⟩
  · rw [FormalRV.QParam.elab_X]; rfl
  · rw [FormalRV.QParam.elab_H]; rfl


/-- **★ DISCHARGED — `DJObligations.loopsLive`.**  Immediate from `djProg_elab_isGround` and
    `loopsRun_of_isGround`: `djFuel = 64 = 54 + 10`, so the elaborate is ground and a ground
    circuit has no loop to run.

    ⚠⚠ AND THAT IS EXACTLY WHY THE FIELD IS VACUOUS.  The proof never mentions `n`, never uses
    `hw`, and would go through verbatim at `n = 0` — §9's FINDING 1, now with the discharge in
    hand rather than only the witness.  ★ The obligation that does the work is
    `dj_loopsLiveSource_holds`, on the SOURCE, where the `forRange`s still exist. Discharging this
    field is bookkeeping; discharging that one is the guard. -/
theorem dj_loopsLive_holds (dim : Nat) (env : VarEnv) (_hw : dj_W dim env) :
    loopsRun [] env (elabAt djGenv [] (djFuel env) env djProg) = true :=
  loopsRun_of_isGround _ (djProg_elab_isGround env 54) [] env


/-! ### §12.2 `lowers` — BY COMPOSITION, using `Norm.lean` §1b.2's introduction rules

Each component below is one line: state which rule fires.  That is the whole point of presenting
the lowering's domain as introduction rules rather than as a Boolean analysis — the proof mirrors
the program's own structure, and nothing had to be re-derived here. -/

/-- An `H` layer lowers, ∀ trip count, ∀ offset. -/
theorem hBand_elab_lowers {dim : Nat} (env : VarEnv) (g : Nat) (nE : GExpr) (off : Nat) :
    ((elabAt djGenv [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom [] dim env off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  exact lower_unrollAsc [] (fun k => by rw [FormalRV.QParam.elab_H]; exact lower_H [] _ env off) _

/-- The oracle lowers: each cell is a `CX` or a `skip`. -/
theorem djOracle_elab_lowers {dim : Nat} (env : VarEnv) (f : Nat) (nE aE : GExpr) (off : Nat) :
    ((elabAt djGenv [] (f + 4) env
        (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := djOracle_defines
  show (((elabAt djGenv [] (f + 1 + 1 + 1 + 1) env
      (Circ.call "djOracle" [nE, aE] MapExpr.idM))).toBaseCom [] dim env off).isSome = true
  rw [FormalRV.QParam.elab_call_idM djGenv [] (f + 1 + 1 + 1) env hfind [nE, aE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((elabAt djGenv [] (f + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.ite (GPred.testBit (.lit (aE.eval env [])) (.var "i"))
          (Circ.CX (.var "i") (.lit (nE.eval env []))) Circ.skip))).toBaseCom [] dim env off).isSome
      = true
  rw [FormalRV.QParam.elab_forRange]
  refine lower_unrollAsc [] (fun k => ?_) _
  rw [FormalRV.QParam.elab_ite]
  cases (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env [] + k) :: env) []
  · simp only [Bool.false_eq_true, if_false, FormalRV.QParam.elab_skip]
    exact lower_skip [] env off
  · simp only [if_true, FormalRV.QParam.elab_CX]
    exact lower_CX [] _ _ env off

/-- ★ The joint readout band lowers: `measure ⨾ cif (CX ⨾ X)`, one rule per constructor. -/
theorem recordBand_elab_lowers {dim : Nat} (env : VarEnv) (g : Nat) (nE recE : GExpr) (off : Nat) :
    ((elabAt djGenv [] (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))).toBaseCom [] dim env off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine lower_unrollAsc [] (fun k => ?_) _
  -- ★ no `CX` leg any more: the measurement writes the record itself.
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
    FormalRV.QParam.elab_X]
  exact lower_seq [] (lower_measure [] _ _ env off) (lower_cif [] (lower_X [] _ env off))

/-- **★★★★★ DISCHARGED — `DJObligations.lowers`.**  ∀ `dim`, ∀ `env`, at every `W`-admitted point:
    the elaboration of the Deutsch–Jozsa program lowers into the canonical IR, and the result does
    at least one operation.

    ⚠ `0 < comOps` is not decoration and it is where the `X` gate earns its keep: a lowering that
    was `cskip`, or a `useq` chain of `cskip`s, would satisfy `= some C` and prove nothing.  The
    second component is `X (var "n")`, whose lowering is a single `embedU` leaf, so the count is
    positive INDEPENDENTLY of `n` — this survives even the zero-trip point `W1` excludes. -/
theorem dj_lowers_holds (dim : Nat) (env : VarEnv) (_hw : dj_W dim env) :
    ∃ C : BaseCom dim,
      (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C
        ∧ 0 < comOps C := by
  obtain ⟨C1, h1⟩ := Option.isSome_iff_exists.mp
    (hBand_elab_lowers (dim := dim) env 61 (.var "n") 0)
  obtain ⟨C3, h3⟩ := Option.isSome_iff_exists.mp
    (show ((elabAt djGenv [] (60 + 1) env (Circ.H (.var "n"))).toBaseCom [] dim env 0).isSome = true
      by rw [FormalRV.QParam.elab_H]; exact lower_H [] _ env 0)
  obtain ⟨C4, h4⟩ := Option.isSome_iff_exists.mp
    (djOracle_elab_lowers (dim := dim) env 56 (.var "n") (.var "a") 0)
  obtain ⟨C5, h5⟩ := Option.isSome_iff_exists.mp
    (hBand_elab_lowers (dim := dim) env 57 (.var "n") 0)
  obtain ⟨C6, h6⟩ := Option.isSome_iff_exists.mp
    -- ★ the record base EXPRESSION is `rec + n`, not `rec`: `c[i]` is the slot, and the program
    --   declares `q: rec + n`, so the slot's WIRE is `(rec + n) + i`.
    (recordBand_elab_lowers (dim := dim) env 54 (.var "n") ((GExpr.var "rec").add (.var "n")) 0)
  have h2 : (elabAt djGenv [] (61 + 1) env (Circ.X (.var "n"))).toBaseCom [] dim env 0
      = some (Com.embedU (BaseUCom.X (0 + (GExpr.var "n").eval env []))) := by
    rw [FormalRV.QParam.elab_X]; rfl
  -- ★ the witness is NAMED, so `0 < comOps` is a computation on it and not a second existential
  have heq : (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0
      = some (Com.useq C1 (Com.useq (Com.embedU (BaseUCom.X (0 + (GExpr.var "n").eval env [])))
          (Com.useq C3 (Com.useq C4 (Com.useq C5 C6))))) := by
    show ((elabAt djGenv [] 64 env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.X (.var "n") ⨾ Circ.H (.var "n")
        ⨾ Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom
      [] dim env 0) = _
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
      FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    exact lower_seq_eq [] h1 (lower_seq_eq [] h2 (lower_seq_eq [] h3
      (lower_seq_eq [] h4 (lower_seq_eq [] h5 h6))))
  refine ⟨_, heq, ?_⟩
  -- the `X` leaf contributes exactly one operation, ∀ `n` — so this survives even at `n = 0`
  simp only [comOps]
  omega


/-! ### §12.3 `R` — THE RESOURCE LINE.  INDEPENDENT PATH; NO `BaseCom`, NO STATE, NO MATRIX

`Circ.pevalAt` inlines the oracle call and leaves the three loops SYMBOLIC, so the cost expression
below is a statement about all widths.  Everything here is `CostExpr` arithmetic; nothing in this
section mentions the semantics, which is the norm rule 4 made structural. -/

/-- `+` on `Cost` is componentwise — the `Add` instance wraps `Cost.add`, which `simp` will not
    unfold through `HAdd`.  One lemma, used by every sum below. -/
theorem cost_add_eq (a b : Cost) :
    a + b = { t := a.t + b.t, toff := a.toff + b.toff, cliff := a.cliff + b.cliff,
              rot := a.rot + b.rot, meas := a.meas + b.meas } := rfl

/-- A `CostExpr.sum` of a CONSTANT is that constant repeated — the shape all three of DJ's loops
    have (the oracle's is a constant under an `iteE`, handled next). -/
theorem costSum_const (v : String) (lo hi : GExpr) (c : Cost) (env : VarEnv) (aenv : ArrEnv) :
    (CostExpr.sum v lo hi (CostExpr.lit c)).eval env aenv
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl (fun acc _ => acc + c) {} := rfl

/-- Folding a constant `n` times over `Cost` — read off componentwise. -/
theorem foldl_const_cliff (c : Cost) :
    ∀ (l : List Nat) (a : Cost),
      (l.foldl (fun acc _ => acc + c) a)
        = { t := a.t + l.length * c.t, toff := a.toff + l.length * c.toff,
            cliff := a.cliff + l.length * c.cliff, rot := a.rot + l.length * c.rot,
            meas := a.meas + l.length * c.meas } := by
  intro l
  induction l with
  | nil => intro a; cases a; simp
  | cons k ks ih =>
      intro a
      rw [List.foldl_cons, ih]
      cases a
      simp [cost_add_eq, Nat.succ_mul]
      omega

/-- **The oracle loop: a constant under a compile-time branch sums to the POPULATION COUNT.**

    Stated at an ABSTRACT guard `f : Nat → Bool`, which is the fix the first version needed:
    `Circ.pevalAt` builds the binder as `("i", <substituted lo>.eval env aenv + k) :: env`, so a
    lemma written at a hand-made environment cannot match.  ∀ list, ∀ accumulator. -/
theorem foldl_guard_cost (f : Nat -> Bool) (c : Cost) :
    ∀ (l : List Nat) (acc : Cost),
      (l.foldl (fun acc k => acc + (if f k then c else ({} : Cost))) acc)
        = { t := acc.t + (l.filter f).length * c.t,
            toff := acc.toff + (l.filter f).length * c.toff,
            cliff := acc.cliff + (l.filter f).length * c.cliff,
            rot := acc.rot + (l.filter f).length * c.rot,
            meas := acc.meas + (l.filter f).length * c.meas } := by
  intro l
  induction l with
  | nil => intro acc; cases acc; simp
  | cons k ks ih =>
      intro acc
      obtain ⟨t0, tf, cl, ro, me⟩ := acc
      rw [List.foldl_cons, ih]
      by_cases hb : f k
      · simp [cost_add_eq, hb, List.filter_cons, Nat.succ_mul]
        omega
      · simp [cost_add_eq, hb, List.filter_cons]

/-- `popCountBelow` IS the length of the filtered range — the bridge from §6's definition to the
    shape `foldl_guard_cost` produces. -/
theorem popCountBelow_eq_filter_length (n a : Nat) :
    popCountBelow n a = ((List.range n).filter (fun i => a.testBit i)).length := rfl

/-- **★★★★★ DISCHARGED — `DJObligations.R_holds`.**  The symbolic cost of the partially-evaluated
    program EXISTS and is the closed form of §6, at every environment and every array environment.

    ★ The independent path, end to end, and it never touches the semantics: `Circ.pevalAt` inlines
    the oracle call and keeps all three loops SYMBOLIC, `Circ.costSym` walks that to a `CostExpr`
    with three `sum` nodes, and the two fold lemmas evaluate them at an ABSTRACT width —

        Σ_{i<n} cliff 1  +  cliff 1  +  cliff 1
          +  Σ_{i<n} (if testBit a i then cliff 1 else 0)
          +  Σ_{i<n} cliff 1  +  Σ_{i<n} (meas 1 + cliff 1)
        =  cliff (3n + 2 + popCount)  +  meas n   =  djCost n a.

    ⚠ THE READOUT TERM IS `meas 1 + cliff 1`, NOT `meas 1 + cliff 1 + cliff 1`, AND THE TOTAL IS
    `3n`, NOT `4n`.  This derivation was left at the pre-2026-08-17 cell: `Circ.mzRecord` had a
    `CX q rec` copy AND an `X q` reset, two Cliffords per released qubit.  `Circ.mzInto` writes the
    record with the measurement itself, so only the reset remains.  The `def` three lines below has
    said `3 * n + 2 + popCountBelow n a` since that migration and the eight-point `#guard` agrees;
    only this prose lagged — a number stated in a docstring and contradicted by the code beside it,
    with a green build either way.

    Composed with `GadgetSpec.R_holds_at_every_env` this yields `Circ.costN? = some (djCost n a)`
    for ALL sizes — a ∀-parametric resource claim, not a measurement at one point.

    ⚠ Nothing in this proof mentions `BaseCom`, `c_eval`, or a matrix.  That is `SPEC_NORM` rule 4
    made structural, and it is why `R` closes here while `S` waits on the Hadamard band. -/
theorem dj_R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg) = some ce ∧ dj_R_count ce := by
  refine ⟨_, rfl, ?_⟩
  intro env aenv
  show (CostExpr.eval env aenv _) = _
  -- ⚠ THREE SEPARATE PASSES, AND THE ORDER IS FORCED.  `cost_add_eq` distributes `+` into
  -- components, so it must NOT run until the folds have been rewritten at `Cost` level — that is
  -- why it is not a `@[simp]` lemma.
  simp only [CostExpr.eval]
  simp only [foldl_const_cliff, foldl_guard_cost]
  simp [cost_add_eq, List.length_range, djCost, djN, djA, FormalRV.QParamSpec.Programs.v,
    FormalRV.QParamSpec.Programs.n0, FormalRV.QParamSpec.Oracles.v, FormalRV.QParamSpec.Oracles.n0, GPred.subst, FormalRV.Symbolic.NExpr.subst,
    GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero, Nat.zero_add, popCountBelow_eq_filter_length,
    Cost.mk.injEq]
  omega


#verify_clean FormalRV.Examples.DJ.Spec.dj_loopsLiveSource_holds
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_defines
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_elab_isGround
#verify_clean FormalRV.Examples.DJ.Spec.hBand_elab_isGround
#verify_clean FormalRV.Examples.DJ.Spec.recordBand_elab_isGround
#verify_clean FormalRV.Examples.DJ.Spec.djProg_elab_isGround
#verify_clean FormalRV.Examples.DJ.Spec.dj_loopsLive_holds
#verify_clean FormalRV.Examples.DJ.Spec.hBand_elab_lowers
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_elab_lowers
#verify_clean FormalRV.Examples.DJ.Spec.recordBand_elab_lowers
#verify_clean FormalRV.Examples.DJ.Spec.dj_lowers_holds
#verify_clean FormalRV.Examples.DJ.Spec.cost_add_eq
#verify_clean FormalRV.Examples.DJ.Spec.costSum_const
#verify_clean FormalRV.Examples.DJ.Spec.foldl_const_cliff
#verify_clean FormalRV.Examples.DJ.Spec.foldl_guard_cost
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_eq_filter_length
#verify_clean FormalRV.Examples.DJ.Spec.dj_R_holds


/-! ### §12.4 `N_refuted` — THE BORN READ-OFF AT THE FALSIFYING CONFIGURATION

★ This is the FIRST semantic obligation of the exercise suite to close: everything above §12.3 is
structural (groundness, the lowering's domain) or resource (`CostExpr` arithmetic).  Here the
canonical path is walked end to end — `elabAt` ⟶ `Circ.toBaseCom` ⟶ `c_eval` ⟶ a trace — on one
concrete configuration.

⚠ **Instantiation is legitimate HERE and only here.**  `SPEC_NORM.md` rule 1 says a `#guard` at one
size is a sanity check and never the claim; `N_false_at` is the one field whose CONTENT is a single
configuration, so a proof at that configuration is the whole obligation rather than a sample of it.

**The mechanism, in one line:** at `n = 1, a = 2` bit `0` of the secret is CLEAR, so `djOracle`
emits NO `CX`; the two `H 0` gates then meet with nothing between them and CANCEL, input wire `0`
never leaves `|0⟩`, both `Com.meas` nodes take their `0` branch, the record band is never written,
and `probAllRecordsZero` reads `1` where `dj_S` demands `0`.  ★ That is exactly `W5` failing —
`djF_overflow_is_constant` (§7) is the same fact on the function side. -/

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)

/-- **★ A MEASUREMENT WHOSE WIRE THE STATE ALREADY FIXES TO `0` TAKES THE `0` BRANCH, EXACTLY.**

    ∀ `dim`, ∀ wire, ∀ BOTH branch programs, ∀ pure state — the `1` branch is not "small", it is
    annihilated, so the surviving term is the `0` branch applied to the UNCHANGED state.

    ★ Reusable: this is the shape of every `Circ.mzInto` cell in `dj`, `grover` and `measurePhase`,
    and the hypotheses are exactly the two projector facts a per-wire argument supplies. -/
theorem meas_on_clear_wire {dim n : Nat} (A B : BaseCom dim)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h1 : BaseUCom.proj n dim true * ψ = 0) (h0 : BaseUCom.proj n dim false * ψ = ψ) :
    c_eval (Com.meas n A B) (ψ * ψᴴ) = c_eval B (ψ * ψᴴ) := by
  rw [BaseCom.c_eval_meas, conj_outer_product (BaseUCom.proj n dim true) ψ,
    conj_outer_product (BaseUCom.proj n dim false) ψ, h1, h0, Matrix.conjTranspose_zero,
    Matrix.mul_zero, BaseCom.c_eval_zero, zero_add]

/-- **★ THE TRACE OF A TWO-BRANCH PURE STATE.**  On DISTINCT basis labels the cross terms vanish
    and the weight is `|a|² + |b|²`.  ∀ `dim`, ∀ coefficients, ∀ labels.

    ⚠ The label-distinctness hypothesis is load-bearing, not bookkeeping: without it the cross
    terms contribute and the identity is false. -/
theorem trace_two_term {dim : Nat} (a b : ℂ) (f g : Nat → Bool)
    (hfg : funbool_to_nat dim f ≠ funbool_to_nat dim g) :
    Matrix.trace ((a • f_to_vec dim f + b • f_to_vec dim g)
        * (a • f_to_vec dim f + b • f_to_vec dim g)ᴴ)
      = a * star a + b * star b := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [show f_to_vec dim f * (f_to_vec dim f)ᴴ
        = FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim f f from rfl,
    show f_to_vec dim f * (f_to_vec dim g)ᴴ
        = FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim f g from rfl,
    show f_to_vec dim g * (f_to_vec dim f)ᴴ
        = FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim g f from rfl,
    show f_to_vec dim g * (f_to_vec dim g)ᴴ
        = FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim g g from rfl,
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta,
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta,
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta,
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta,
    if_pos rfl, if_pos rfl, if_neg hfg, if_neg (Ne.symm hfg)]
  ring

/-- The two branch labels at `djEnvOverflow`: everything `false` except wire `1`, which carries
    `b`.  ★ Wire `1` is the TARGET (`djN djEnvOverflow = 1`); the input band is `[0,1)`, wire `2`
    is unused padding (`rec + n = 3` qubits are declared) and the record band is `[3,4)`. -/
def ovF (b : Bool) : Nat → Bool := update (fun _ => false) 1 b

@[simp] theorem ovF_zero (b : Bool) : ovF b 0 = false := rfl
@[simp] theorem ovF_three (b : Bool) : ovF b 3 = false := rfl
@[simp] theorem ovF_one (b : Bool) : ovF b 1 = b := rfl

/-- The state after the unitary prefix: input wire `0` back in `|0⟩`, target wire `1` in `|−⟩`. -/
noncomputable def ovPsi : Matrix (Fin (2 ^ 4)) (Fin 1) ℂ :=
  (Real.sqrt 2 / 2 : ℂ) • f_to_vec 4 (ovF false)
    + ((-1 : ℂ) * (Real.sqrt 2 / 2 : ℂ)) • f_to_vec 4 (ovF true)

/-- **THE LOWERING AT `djEnvOverflow`, WRITTEN OUT.**  ⚠ `Circ.toBaseCom` is `noncomputable`, so
    this cannot be `#eval`-ed or `decide`-d — it is `rfl`, i.e. the kernel's own reduction of the
    elaborator and the lowering at this environment.  §10's `#guard` on `comReady` only said the
    lowering EXISTS; this says what it is. -/
noncomputable def djOverflowCom : BaseCom 4 :=
  Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0)))
    (Com.useq (Com.embedU (BaseUCom.X 1))
      (Com.useq (Com.embedU (BaseUCom.H 1))
        -- ★ the ORACLE, and it is EMPTY: `testBit 2 0 = false`, so the one loop cell is `skip`
        (Com.useq (Com.useq Com.cskip Com.cskip)
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0)))
            -- ★ THE RELEASE, as `Circ.mzInto 0 ((rec+n)+0)` with `rec = 2`, `n = 1`, i.e. the
            --   record slot is WIRE 3.  It used to be
            --   `meas 0 cskip cskip ⨾ meas 0 (CNOT 0 2 ⨾ X 0) cskip` — a bare collapse, then a
            --   re-measurement of the SAME wire guarding a COPY to the record.  The measurement now
            --   writes record wire 3 itself, and the reset is guarded by wire 3.
            --   ⚠ RE-MEASURED 2026-08-17: the slot moved from 2 to 3 with `djRecBase`; nothing
            --   else in this term changed, and `djEnvOverflow_lowering` is still `rfl`.
            (Com.useq Com.cskip
              (Com.useq (Com.meas 0 (Com.embedU (BaseUCom.X 3)) Com.cskip)
                (Com.meas 3 (Com.embedU (BaseUCom.X 0)) Com.cskip)))))))

theorem djEnvOverflow_lowering :
    (elabAt djGenv [] (djFuel djEnvOverflow) djEnvOverflow djProg).toBaseCom [] 4 djEnvOverflow 0
      = some djOverflowCom := rfl

/-- ★★ **THE TWO `H 0` GATES CANCEL.**  With no oracle `CX` between them the unitary prefix acts
    only on the target wire, and the all-zero basis state goes to `ovPsi`.

    ⚠ The proof is a COMMUTATION, not a computation: `H 0` is moved past `X 1` and `H 1` by
    `pad_u_disjoint_comm` (disjoint wires) and then annihilated by `H_H_eq_one`.  Expanding the two
    `H 0`s instead would produce eight terms that have to recombine. -/
theorem ov_prefix_vector :
    uc_eval (BaseUCom.H 0 : BaseUCom 4) *
      (uc_eval (BaseUCom.H 1 : BaseUCom 4) *
        (uc_eval (BaseUCom.X 1 : BaseUCom 4) *
          (uc_eval (BaseUCom.H 0 : BaseUCom 4) * f_to_vec 4 (fun _ => false))))
      = ovPsi := by
  have hXH : uc_eval (BaseUCom.X 1 : BaseUCom 4) * uc_eval (BaseUCom.H 0 : BaseUCom 4)
      = uc_eval (BaseUCom.H 0 : BaseUCom 4) * uc_eval (BaseUCom.X 1 : BaseUCom 4) :=
    pad_u_disjoint_comm 4 1 0 _ _ (by omega) (by omega) (by omega)
  have hHH : uc_eval (BaseUCom.H 1 : BaseUCom 4) * uc_eval (BaseUCom.H 0 : BaseUCom 4)
      = uc_eval (BaseUCom.H 0 : BaseUCom 4) * uc_eval (BaseUCom.H 1 : BaseUCom 4) :=
    pad_u_disjoint_comm 4 1 0 _ _ (by omega) (by omega) (by omega)
  have hinv : uc_eval (BaseUCom.H 0 : BaseUCom 4) * uc_eval (BaseUCom.H 0 : BaseUCom 4)
      = (1 : Square 4) := H_H_eq_one 4 0 (by omega)
  rw [← Matrix.mul_assoc (uc_eval (BaseUCom.X 1 : BaseUCom 4)), hXH, Matrix.mul_assoc,
    ← Matrix.mul_assoc (uc_eval (BaseUCom.H 1 : BaseUCom 4)), hHH, Matrix.mul_assoc,
    ← Matrix.mul_assoc (uc_eval (BaseUCom.H 0 : BaseUCom 4)), hinv, Matrix.one_mul]
  -- what is left is `H 1 · X 1` on the all-zero state: the target wire in `|−⟩`
  rw [f_to_vec_X_uc_eval 4 1 (by omega), f_to_vec_H_uc_eval 4 1 (by omega)]
  show (Real.sqrt 2 / 2 : ℂ) • f_to_vec 4 (update (ovF true) 1 false)
      + ((if ovF true 1 then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ))
        • f_to_vec 4 (update (ovF true) 1 true) = ovPsi
  rw [ovF_one, if_pos rfl]
  show (Real.sqrt 2 / 2 : ℂ) • f_to_vec 4 (update (update (fun _ => false) 1 true) 1 false)
      + _ • f_to_vec 4 (update (update (fun _ => false) 1 true) 1 true) = ovPsi
  rw [update_idem, update_idem]
  rfl

/-- Input wire `0` is `|0⟩`: the outcome-`1` projector ANNIHILATES the state. -/
theorem proj0_true_ovPsi : BaseUCom.proj 0 4 true * ovPsi = 0 := by
  simp only [ovPsi, Matrix.mul_add, Matrix.mul_smul,
    proj_true_on_f_to_vec 4 0 (by omega), ovF_zero]
  simp

/-- …and the outcome-`0` projector FIXES it. -/
theorem proj0_false_ovPsi : BaseUCom.proj 0 4 false * ovPsi = ovPsi := by
  simp only [ovPsi, Matrix.mul_add, Matrix.mul_smul,
    proj_false_on_f_to_vec 4 0 (by omega), ovF_zero]
  simp

/-- ★ The record wire `3` reads 0 with certainty, so the TRUE projector annihilates it.  Needed now
    that the release's second `Com.meas` guards on the RECORD rather than re-measuring the qubit. -/
theorem proj3_true_ovPsi : BaseUCom.proj 3 4 true * ovPsi = 0 := by
  simp only [ovPsi, Matrix.mul_add, Matrix.mul_smul,
    proj_true_on_f_to_vec 4 3 (by omega), ovF_three]
  simp

/-- The record wire `3` was never written, so the record projector fixes the state too. -/
theorem proj3_false_ovPsi : BaseUCom.proj 3 4 false * ovPsi = ovPsi := by
  simp only [ovPsi, Matrix.mul_add, Matrix.mul_smul,
    proj_false_on_f_to_vec 4 3 (by omega), ovF_three]
  simp

/-- ★★★ **THE CHANNEL.**  The whole lowered program, on `|0000⟩⟨0000|`, is `|ovPsi⟩⟨ovPsi|`:
    both `Com.meas` nodes see wire `0` already clear, so neither branch body ever fires. -/
theorem ovCom_channel :
    c_eval djOverflowCom (pureOf 4 (fun _ => false)) = ovPsi * ovPsiᴴ := by
  show c_eval _ (pureOf 4 (fun _ => false)) = _
  simp only [djOverflowCom, BaseCom.c_eval_useq, BaseCom.c_eval_skip, BaseCom.c_eval_embedU,
    pureOf]
  rw [conj_outer_product (uc_eval (BaseUCom.H 0 : BaseUCom 4)) (f_to_vec 4 (fun _ => false)),
    conj_outer_product (uc_eval (BaseUCom.X 1 : BaseUCom 4)) _,
    conj_outer_product (uc_eval (BaseUCom.H 1 : BaseUCom 4)) _,
    conj_outer_product (uc_eval (BaseUCom.H 0 : BaseUCom 4)) _,
    ov_prefix_vector,
    -- ★ the FIRST `meas` guards on the QUBIT (clear), so the record write never fires …
    meas_on_clear_wire (Com.embedU (BaseUCom.X 3)) Com.cskip ovPsi
      proj0_true_ovPsi proj0_false_ovPsi,
    BaseCom.c_eval_skip,
    -- … and the SECOND now guards on the RECORD (also clear, because nothing wrote it), so the
    -- reset never fires either.  Before the record was real this was a second read of wire 0.
    meas_on_clear_wire (Com.embedU (BaseUCom.X 0)) Com.cskip ovPsi
      proj3_true_ovPsi proj3_false_ovPsi,
    BaseCom.c_eval_skip]

/-- The state carries unit weight: `(√2/2)² + (−√2/2)² = 1`. -/
theorem ovPsi_trace : Matrix.trace (ovPsi * ovPsiᴴ) = 1 := by
  -- ★ the two labels are `0` and `4`, and the `show` is what pins them: DEFEQ, not `decide`
  have hlab : funbool_to_nat 4 (ovF false) ≠ funbool_to_nat 4 (ovF true) := by
    show (0 : Nat) ≠ 4
    omega
  have hstar : star (Real.sqrt 2 / 2 : ℂ) = (Real.sqrt 2 / 2 : ℂ) := by simp
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [ovPsi, trace_two_term _ _ _ _ hlab, star_mul', hstar,
    show star (-1 : ℂ) = -1 from by simp]
  ring_nf
  rw [hsq]
  norm_num

/-- ★★★★ **THE RECORD READS `0` WITH PROBABILITY `1` AT `djEnvOverflow`** — where `dj_S` demands
    `0`, because `djA djEnvOverflow = 2 ≠ 0`.

    ⚠ Routed through `probAllRecordsZero_one` (§3), so the number is the SHIPPED `outcomeProb` at
    this width and not a second read-off. -/
theorem ov_probAllRecordsZero :
    probAllRecordsZero 4 (c_eval djOverflowCom (pureOf 4 (fun _ => false))) 3 1 = 1 := by
  rw [probAllRecordsZero_one, ovCom_channel]
  show (Matrix.trace (BaseUCom.proj 3 4 false * (ovPsi * ovPsiᴴ)
      * (BaseUCom.proj 3 4 false)ᴴ)).re = 1
  rw [conj_outer_product (BaseUCom.proj 3 4 false) ovPsi, proj3_false_ovPsi, ovPsi_trace]
  simp

/-- **★★★★★ DISCHARGED — `DJObligations.N_refuted`.**  `dj_S` is FALSE at `djEnvOverflow`.

    ★ Together with `djEnvOverflow_violates_exactly_W5` (§7) this is a complete negative control:
    the configuration violates exactly one `W` clause, and the spec genuinely fails there.  A
    negative control that could not be shown to fail is decoration; this one is a theorem. -/
theorem dj_N_refuted_holds : ¬ dj_N_false_at := by
  intro h
  have hS := h djOverflowCom djEnvOverflow_lowering
  rw [dj_S, show djRecBase djEnvOverflow = 3 from rfl, show djN djEnvOverflow = 1 from rfl,
    ov_probAllRecordsZero, show djA djEnvOverflow = 2 from rfl] at hS
  norm_num at hS

#verify_clean FormalRV.Examples.DJ.Spec.meas_on_clear_wire
#verify_clean FormalRV.Examples.DJ.Spec.trace_two_term
#verify_clean FormalRV.Examples.DJ.Spec.djEnvOverflow_lowering
#verify_clean FormalRV.Examples.DJ.Spec.ov_prefix_vector
#verify_clean FormalRV.Examples.DJ.Spec.proj0_true_ovPsi
#verify_clean FormalRV.Examples.DJ.Spec.proj0_false_ovPsi
#verify_clean FormalRV.Examples.DJ.Spec.proj3_false_ovPsi
#verify_clean FormalRV.Examples.DJ.Spec.ovCom_channel
#verify_clean FormalRV.Examples.DJ.Spec.ovPsi_trace
#verify_clean FormalRV.Examples.DJ.Spec.ov_probAllRecordsZero
#verify_clean FormalRV.Examples.DJ.Spec.dj_N_refuted_holds


/-! ### §12.5 ★★★★★★ THE PHASE-KICKBACK CALCULUS — the shared layer `S` was missing

⚠⚠ **THE REUSE SURVEY SAID THIS NEEDED `H^{⊗n}` ON A SIGNED SUPERPOSITION.  IT DOES NOT.**
`HANDOFF_2026-08-14.md` §BEFORE YOU PROVE named that theorem as "the single highest-value missing
theorem in the development" and the core of DJ's `S`, Grover's `S` and Lookup's coherence.  What is
actually needed is smaller AND more general: the target wire sits in `|−⟩`, so every oracle `CX`
into it is PHASE KICKBACK and the state never entangles.

★ **AND THE FORM MATTERS.**  The state-level statement (`cnot_minusAt`) is NOT enough, because when
the oracle fires the input band is in `|+…+⟩` — not a basis state, so there is nothing to apply it
to without expanding `2ⁿ` terms.  The usable form is the OPERATOR identity `cnot_minusProj`:

      CNOT b c · P₋(c)  =  Z b · P₋(c)

— on the `|−⟩` eigenspace of wire `c`, a `CNOT` INTO `c` *is* a `Z` on its control.  With it the
whole Deutsch–Jozsa front collapses per wire to `H · Z^{aᵢ} · H = X^{aᵢ}`, both of whose factors are
already in the tree, and no `2ⁿ`-term sum appears anywhere in the argument.

Everything in this section is ∀-quantified in `dim`, in the wires and in the surrounding assignment.
`§12.4`'s `ovPsi` is the `dim = 4, c = 1` instance (`ovPsi_eq_minusAt`, by `rfl`).
-/

/-- `|−⟩` on wire `c`, `|f⟩` everywhere else.  ⚠ `f c` is IGNORED (both branches overwrite it),
    which is what makes the update lemmas below unconditional. -/
noncomputable def minusAt (dim c : Nat) (f : Nat → Bool) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f c false)
    + ((-1 : ℂ) * (Real.sqrt 2 / 2 : ℂ)) • f_to_vec dim (update f c true)

theorem minusAt_update_self (dim c : Nat) (f : Nat → Bool) (v : Bool) :
    minusAt dim c (update f c v) = minusAt dim c f := by
  simp only [minusAt, update_idem]

/-- ★ **THE KICKBACK.**  A `CNOT` whose TARGET is in `|−⟩` does not entangle: it multiplies by
    `(−1)^{control}` and leaves the state alone.  This is the one object DJ's `S` was missing. -/
theorem cnot_minusAt (dim b c : Nat) (hb : b < dim) (hc : c < dim) (hbc : b ≠ c)
    (f : Nat → Bool) :
    uc_eval (BaseUCom.CNOT b c : BaseUCom dim) * minusAt dim c f
      = (if f b then (-1 : ℂ) else 1) • minusAt dim c f := by
  have hb0 : update f c false b = f b := update_neq f c b false hbc
  have hb1 : update f c true b = f b := update_neq f c b true hbc
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_CNOT_proved dim b c _ hb hc hbc, update_eq, hb0, hb1, update_idem]
  by_cases h : f b
  · simp only [h, if_pos, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false]
    module
  · simp only [h, if_neg, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false]
    module

/-- …and a `Z` on the SAME control wire does exactly the same thing. -/
theorem z_minusAt (dim b c : Nat) (hb : b < dim) (hbc : b ≠ c) (f : Nat → Bool) :
    uc_eval (BaseUCom.Z b : BaseUCom dim) * minusAt dim c f
      = (if f b then (-1 : ℂ) else 1) • minusAt dim c f := by
  have hb0 : update f c false b = f b := update_neq f c b false hbc
  have hb1 : update f c true b = f b := update_neq f c b true hbc
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_Z_uc_eval dim b hb, hb0, hb1]
  module

/-- An `X` off the `|−⟩` wire just flips its own bit. -/
theorem x_minusAt (dim i c : Nat) (hi : i < dim) (hic : i ≠ c) (f : Nat → Bool) :
    uc_eval (BaseUCom.X i : BaseUCom dim) * minusAt dim c f
      = minusAt dim c (update f i (!f i)) := by
  have h0 : update f c false i = f i := update_neq f c i false hic
  have h1 : update f c true i = f i := update_neq f c i true hic
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul, f_to_vec_X_uc_eval dim i hi,
    h0, h1, update_comm f c i false (!f i) (Ne.symm hic),
    update_comm f c i true (!f i) (Ne.symm hic)]

/-! ### Labels, and the two branches of `minusAt` are distinct -/

/-- `funbool_to_nat` DETERMINES the function on `[0,n)` — the converse of `funbool_to_nat_congr`,
    which the repo has only in the forward direction. -/
theorem funbool_to_nat_eq_imp : ∀ (n : Nat) (f g : Nat → Bool),
    funbool_to_nat n f = funbool_to_nat n g → ∀ i, i < n → f i = g i := by
  intro n
  induction n with
  | zero => intro f g _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro f g h i hi
      rw [funbool_to_nat_succ, funbool_to_nat_succ] at h
      have hk : f k = g k := by
        cases hf : f k <;> cases hg : g k <;> rw [hf, hg] at h <;> simp at h ⊢ <;> omega
      have hrest : funbool_to_nat k f = funbool_to_nat k g := by
        rw [hk] at h
        cases hg : g k <;> rw [hg] at h <;> simp at h <;> omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih f g hrest i hlt
      · subst heq; exact hk

theorem funbool_to_nat_update_ne (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    funbool_to_nat dim (update f c false) ≠ funbool_to_nat dim (update f c true) := by
  intro h
  have hc' := funbool_to_nat_eq_imp dim _ _ h c hc
  rw [update_eq, update_eq] at hc'
  exact Bool.noConfusion hc'

theorem sqrt2_half_sq : (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2 : ℂ) = 1 / 2 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  field_simp
  linear_combination hsq

theorem star_sqrt2_half : star (Real.sqrt 2 / 2 : ℂ) = (Real.sqrt 2 / 2 : ℂ) := by simp

/-- ★ **THE `|−⟩` STATE CARRIES UNIT WEIGHT.**  ∀ `dim`, ∀ wire, ∀ surrounding assignment. -/
theorem trace_minusAt (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    Matrix.trace (minusAt dim c f * (minusAt dim c f)ᴴ) = 1 := by
  rw [minusAt, trace_two_term _ _ _ _ (funbool_to_nat_update_ne dim c hc f),
    star_mul', star_sqrt2_half, show star (-1 : ℂ) = -1 from by simp]
  ring_nf
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 from by
    rw [sq]; exact_mod_cast (by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num :
        ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2)]
  norm_num

/-! ### The projector calculus on `minusAt`, off the `|−⟩` wire -/

/-- A computational-basis projector on a wire OTHER than the `|−⟩` wire reads `f` there. -/
theorem proj_minusAt (dim q c : Nat) (hq : q < dim) (hqc : q ≠ c) (b : Bool) (f : Nat → Bool) :
    BaseUCom.proj q dim b * minusAt dim c f
      = if f q = b then minusAt dim c f else 0 := by
  have h0 : update f c false q = f q := update_neq f c q false hqc
  have h1 : update f c true q = f q := update_neq f c q true hqc
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    FormalRV.Framework.f_to_vec_proj dim q hq b, h0, h1]
  by_cases h : f q = b <;> simp [h]

theorem proj_minusAt_eq (dim q c : Nat) (hq : q < dim) (hqc : q ≠ c) (f : Nat → Bool) :
    BaseUCom.proj q dim (f q) * minusAt dim c f = minusAt dim c f := by
  rw [proj_minusAt dim q c hq hqc (f q) f, if_pos rfl]

theorem proj_minusAt_ne (dim q c : Nat) (hq : q < dim) (hqc : q ≠ c) (b : Bool)
    (f : Nat → Bool) (hb : f q ≠ b) :
    BaseUCom.proj q dim b * minusAt dim c f = 0 := by
  rw [proj_minusAt dim q c hq hqc b f, if_neg hb]

/-! ### `minusProj`: the OPERATOR form, which is what lets the kickback fire mid-circuit -/

/-- `minusProj` on a basis state: a phase times the `|−⟩` state. -/
theorem minusProj_f_to_vec (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    minusProj c dim * f_to_vec dim f
      = ((if f c then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)) • minusAt dim c f := by
  show uc_eval (BaseUCom.H c : BaseUCom dim) * BaseUCom.proj c dim true
      * uc_eval (BaseUCom.H c : BaseUCom dim) * f_to_vec dim f = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, f_to_vec_H_uc_eval dim c hc f]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    proj_true_on_f_to_vec dim c hc, proj_true_on_f_to_vec dim c hc,
    update_eq, update_eq]
  simp only [Bool.false_eq_true, if_false, if_true, smul_zero, zero_add]
  rw [Matrix.mul_smul, f_to_vec_H_uc_eval dim c hc, update_eq]
  simp only [if_true, update_idem]
  rw [minusAt]

/-- ★ `minusProj` FIXES the `|−⟩` state — so it can be inserted anywhere in the operator chain. -/
theorem minusProj_minusAt (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    minusProj c dim * minusAt dim c f = minusAt dim c f := by
  have hcoef : (Real.sqrt 2 / 2 : ℂ) * (1 * (Real.sqrt 2 / 2 : ℂ))
      + (-1 : ℂ) * (Real.sqrt 2 / 2 : ℂ) * ((-1 : ℂ) * (Real.sqrt 2 / 2 : ℂ)) = 1 := by
    have h := sqrt2_half_sq
    linear_combination 2 * h
  conv_lhs => rw [minusAt]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    minusProj_f_to_vec dim c hc, minusProj_f_to_vec dim c hc,
    update_eq, update_eq, minusAt_update_self, minusAt_update_self]
  simp only [Bool.false_eq_true, if_false, if_true, smul_smul]
  rw [← add_smul, hcoef, one_smul]

/-- `minusProj` IS a single-wire pad — which is what makes every commutation below one lemma. -/
theorem minusProj_eq_pad (dim c : Nat) :
    minusProj c dim = pad_u dim c (rotation (Real.pi / 2) 0 Real.pi
      * BaseUCom.bool_to_matrix true * rotation (Real.pi / 2) 0 Real.pi) := by
  show pad_u dim c _ * pad_u dim c _ * pad_u dim c _ = _
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u]

/-- A gate off the `|−⟩` wire commutes past `minusProj`. -/
theorem pad_comm_minusProj (dim q c : Nat) (hqc : q ≠ c) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim q A * minusProj c dim = minusProj c dim * pad_u dim q A := by
  rw [minusProj_eq_pad]
  exact pad_u_disjoint_comm' dim q c _ _ hqc

/-- ★★★★★★ **THE KICKBACK, AS AN OPERATOR IDENTITY.**  On the `|−⟩` eigenspace of wire `c`, a
    `CNOT` INTO that wire IS a `Z` on its control.

    ★ This — not the state-level `cnot_minusAt` — is the form Deutsch–Jozsa needs, because when the
    oracle fires the input band is in `|+…+⟩`, which is NOT a basis state.  With this the whole
    front collapses to `H · Z^{aᵢ} · H = X^{aᵢ}` per wire, with no `2ⁿ`-term sum anywhere. -/
theorem cnot_minusProj (dim b c : Nat) (hb : b < dim) (hc : c < dim) (hbc : b ≠ c) :
    uc_eval (BaseUCom.CNOT b c : BaseUCom dim) * minusProj c dim
      = uc_eval (BaseUCom.Z b : BaseUCom dim) * minusProj c dim := by
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat_to_funbool, Matrix.mul_assoc, Matrix.mul_assoc,
    minusProj_f_to_vec dim c hc, Matrix.mul_smul, Matrix.mul_smul,
    cnot_minusAt dim b c hb hc hbc, z_minusAt dim b c hb hbc]

/-! ### §C. The joint readout band, one cell -/

/-- The dual of `meas_on_clear_wire`: a wire the state fixes to `1` takes the `1` branch. -/
theorem meas_on_set_wire {dim n : Nat} (A B : BaseCom dim)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h1 : BaseUCom.proj n dim true * ψ = ψ) (h0 : BaseUCom.proj n dim false * ψ = 0) :
    c_eval (Com.meas n A B) (ψ * ψᴴ) = c_eval A (ψ * ψᴴ) := by
  rw [BaseCom.c_eval_meas, conj_outer_product (BaseUCom.proj n dim true) ψ,
    conj_outer_product (BaseUCom.proj n dim false) ψ, h1, h0, Matrix.conjTranspose_zero,
    Matrix.mul_zero, BaseCom.c_eval_zero, add_zero]

/-- A `CNOT` entirely off the `|−⟩` wire is the ordinary basis action on both branches. -/
theorem cnot_off_minusAt (dim i r c : Nat) (hi : i < dim) (hr : r < dim) (hir : i ≠ r)
    (hic : i ≠ c) (hrc : r ≠ c) (f : Nat → Bool) :
    uc_eval (BaseUCom.CNOT i r : BaseUCom dim) * minusAt dim c f
      = minusAt dim c (update f r (xor (f r) (f i))) := by
  have hi0 : update f c false i = f i := update_neq f c i false hic
  have hi1 : update f c true i = f i := update_neq f c i true hic
  have hr0 : update f c false r = f r := update_neq f c r false hrc
  have hr1 : update f c true r = f r := update_neq f c r true hrc
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_CNOT_proved dim i r _ hi hr hir, hi0, hi1, hr0, hr1,
    update_comm f c r false (xor (f r) (f i)) (Ne.symm hrc),
    update_comm f c r true (xor (f r) (f i)) (Ne.symm hrc)]

/-- One `Circ.mzInto` cell's effect on the basis assignment: copy `f i` onto the record wire `r`,
    then clear `i`. -/
def recStep (f : Nat → Bool) (i r : Nat) : Nat → Bool :=
  update (update f r (xor (f r) (f i))) i false

/-- **★★★★★ THE JOINT READOUT CELL, ON THE DENSITY RAIL.**  `mzInto i r`, lowered, maps the
    `|−⟩`-carrying state `minusAt dim c f` to `minusAt dim c (recStep f i r)` — the record wire
    picks up `f i` and the input wire is reset.

    ★ ∀ `dim`, ∀ wires (only pairwise-distinctness and range are assumed), ∀ assignment. This is
    the `Layer-2` half of the handoff's "single biggest shared missing object": the same cell is the
    last line of `dj`, the last line of `grover` and the whole body of `measurePhase`.

    ⚠★★★ **AND IT NOW CARRIES `hr0 : f r = false` — THE RECORD-STARTS-AT-ZERO CONTRACT, AS A
    HYPOTHESIS.** This is not a hypothesis added to make a proof go through; it is the precondition
    the cell genuinely has, and the old shape hid it. A record write is `r := r XOR outcome`
    (`GateLangLower.lean`, `.measure` arm), so the second `Com.meas` reads `xor (f r) (f i)`. With
    `f r = false` that is the outcome and the reset fires exactly when it should. With `f r = true`
    the two cancel: the guard reads `false` on a SET input wire, the reset never runs, and the cell
    does NOT compute `recStep`. The old cell could not see this because it re-measured the qubit
    rather than the record, so its guard never depended on `f r` at all.

    ⇒ This is the same contract `FormalRV/QParamSpec/Parser.lean`'s `checkFile` enforces syntactically
    (write-once + slots in time order); here it appears as the semantic side condition it is. -/
theorem recCell_minusAt (dim i r c : Nat) (hi : i < dim) (hr : r < dim) (hir : i ≠ r)
    (hic : i ≠ c) (hrc : r ≠ c) (f : Nat → Bool) (hr0 : f r = false) :
    c_eval (Com.useq (Com.meas i (Com.embedU (BaseUCom.X r)) Com.cskip)
             (Com.meas r (Com.embedU (BaseUCom.X i)) Com.cskip))
        (minusAt dim c f * (minusAt dim c f)ᴴ)
      = minusAt dim c (recStep f i r) * (minusAt dim c (recStep f i r))ᴴ := by
  rw [BaseCom.c_eval_useq]
  by_cases h : f i
  · -- outcome 1: the record write fires, then the record guard fires and resets the qubit
    rw [meas_on_set_wire _ Com.cskip _
        (by simpa [h] using proj_minusAt_eq dim i c hi hic f)
        (proj_minusAt_ne dim i c hi hic false f (by simp [h])),
      BaseCom.c_eval_embedU,
      conj_outer_product (uc_eval (BaseUCom.X r : BaseUCom dim)) _,
      x_minusAt dim r c hr hrc]
    -- `update f r (!f r) r` simp-normalises to `!f r`, so the rewrite that turns it into `true`
    -- is `hr0`, not a fact about `update`.
    rw [meas_on_set_wire _ Com.cskip _
        (by simpa [hr0] using proj_minusAt_eq dim r c hr hrc (update f r (!f r)))
        (proj_minusAt_ne dim r c hr hrc false (update f r (!f r)) (by simp [hr0])),
      BaseCom.c_eval_embedU,
      conj_outer_product (uc_eval (BaseUCom.X i : BaseUCom dim)) _,
      x_minusAt dim i c hi hic]
    rw [show update (update f r (!f r)) i (!update f r (!f r) i) = recStep f i r from by
      rw [update_neq f r i (!f r) hir]
      simp [recStep, h, hr0]]
  · -- outcome 0: neither branch fires, and the record was already clear
    simp only [Bool.not_eq_true] at h
    rw [meas_on_clear_wire _ Com.cskip _
        (proj_minusAt_ne dim i c hi hic true f (by simp [h]))
        (by simpa [h] using proj_minusAt_eq dim i c hi hic f),
      BaseCom.c_eval_skip,
      meas_on_clear_wire _ Com.cskip _
        (proj_minusAt_ne dim r c hr hrc true f (by simp [hr0]))
        (by simpa [hr0] using proj_minusAt_eq dim r c hr hrc f),
      BaseCom.c_eval_skip]
    rw [show recStep f i r = f from by
      simp [recStep, h, hr0]
      funext x
      by_cases hx : x = i <;> by_cases hy : x = r <;> simp_all [update]]

/-! ### §D. The joint Born read-off, at an ABSTRACT band width -/

/-- Peeling the band projector at its TOP index. -/
theorem recProj_succ (dim rec n : Nat) :
    recProj dim rec (n + 1) = recProj dim rec n * BaseUCom.proj (rec + n) dim false := by
  show ((List.range (n + 1)).map _).prod = ((List.range n).map _).prod * _
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

/-- ★★ **THE BAND PROJECTOR ON A `|−⟩`-CARRYING STATE.**  It is the identity when every record wire
    reads `0`, and ANNIHILATES otherwise — no partial collapse, because each record wire is already
    in a computational eigenstate.  ∀ `dim`, ∀ band base, ∀ band WIDTH, ∀ assignment. -/
theorem recProj_minusAt (dim rec c : Nat) : ∀ (n : Nat),
    (∀ i, i < n → rec + i < dim) → (∀ i, i < n → rec + i ≠ c) → ∀ (f : Nat → Bool),
      recProj dim rec n * minusAt dim c f
        = if (List.range n).all (fun i => ! f (rec + i)) then minusAt dim c f else 0 := by
  intro n
  induction n with
  | zero => intro _ _ f; rw [recProj_zero, Matrix.one_mul]; simp
  | succ k ih =>
      intro hd hc f
      have hdk : rec + k < dim := hd k (by omega)
      have hck : rec + k ≠ c := hc k (by omega)
      rw [recProj_succ, Matrix.mul_assoc, proj_minusAt dim (rec + k) c hdk hck false f,
        List.range_succ, List.all_append]
      by_cases h : f (rec + k)
      · rw [if_neg (by simp [h]), Matrix.mul_zero]
        simp [h]
      · simp only [Bool.not_eq_true] at h
        rw [if_pos (by simp [h]), ih (fun i hi => hd i (by omega)) (fun i hi => hc i (by omega)) f]
        simp [h]

/-- ★★★★★ **THE READ-OFF.**  `probAllRecordsZero` on a `|−⟩`-carrying state is `1` exactly when the
    whole record band reads `0`, and `0` otherwise.  ∀ `dim`, ∀ band, ∀ width.

    ★ This is the last shared object between DJ's `S`, Grover's `S` and `measurePhase`. -/
theorem probAllRecordsZero_minusAt (dim rec c n : Nat) (hc : c < dim)
    (hd : ∀ i, i < n → rec + i < dim) (hne : ∀ i, i < n → rec + i ≠ c) (f : Nat → Bool) :
    probAllRecordsZero dim (minusAt dim c f * (minusAt dim c f)ᴴ) rec n
      = if (List.range n).all (fun i => ! f (rec + i)) then 1 else 0 := by
  show (Matrix.trace (recProj dim rec n * (minusAt dim c f * (minusAt dim c f)ᴴ)
      * (recProj dim rec n)ᴴ)).re = _
  rw [conj_outer_product (recProj dim rec n) (minusAt dim c f),
    recProj_minusAt dim rec c n hd hne f]
  by_cases h : (List.range n).all (fun i => ! f (rec + i))
  · rw [if_pos h, if_pos h, trace_minusAt dim c hc f]
    simp
  · rw [if_neg h, if_neg h, Matrix.conjTranspose_zero, Matrix.mul_zero]
    simp

theorem ovPsi_eq_minusAt : ovPsi = minusAt 4 1 (fun _ => false) := rfl

#verify_clean FormalRV.Examples.DJ.Spec.minusAt_update_self
#verify_clean FormalRV.Examples.DJ.Spec.cnot_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.z_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.x_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.funbool_to_nat_eq_imp
#verify_clean FormalRV.Examples.DJ.Spec.funbool_to_nat_update_ne
#verify_clean FormalRV.Examples.DJ.Spec.sqrt2_half_sq
#verify_clean FormalRV.Examples.DJ.Spec.trace_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.proj_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.minusProj_f_to_vec
#verify_clean FormalRV.Examples.DJ.Spec.minusProj_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.minusProj_eq_pad
#verify_clean FormalRV.Examples.DJ.Spec.pad_comm_minusProj
#verify_clean FormalRV.Examples.DJ.Spec.cnot_minusProj
#verify_clean FormalRV.Examples.DJ.Spec.meas_on_set_wire
#verify_clean FormalRV.Examples.DJ.Spec.cnot_off_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.recCell_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.recProj_succ
#verify_clean FormalRV.Examples.DJ.Spec.recProj_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.probAllRecordsZero_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.ovPsi_eq_minusAt


/-! ### §12.6 ★★★★★★ `S_holds` — THE SEMANTIC OBLIGATION, AT ABSTRACT WIDTH AND ABSTRACT SECRET

★ **THIS IS THE FIRST `S` LINE DISCHARGED IN THE EXERCISE SUITE**, and it is ∀-parametric in
`dim`, in `n`, in the secret `a` and in the record base — not a measurement at one size.

The argument, in five moves, none of which writes a `2ⁿ`-term sum:

  1. `dj_front_vector` — the two `H` bands commute past `X n` / `H n` (disjoint wires), so the
     target is prepared in `|−⟩` FIRST (`xh_prepares_minus`);
  2. `minusProj_minusAt` lets the `|−⟩` PROJECTOR be inserted into the operator chain, and
     `pad_comm_minusProj` slides it past the input band;
  3. `oracle_eq_zprod` — on that eigenspace the whole oracle IS the `Z`-product (§12.5's
     `cnot_minusProj`, lifted over the width by induction);
  4. `hband_sandwich` — `(∏H)(∏Z^{aᵢ})(∏H) = ∏X^{aᵢ}`, purely by disjoint-pad commutation, and
     `xprod_minusAt` then writes the secret onto the input band;
  5. `recBand_minusAt` moves it to the records and `probAllRecordsZero_minusAt` reads it off.

⚠ `W5` (`a < 2ⁿ`) is consumed EXACTLY ONCE, at the very last step, by `djF_exists_set_bit`: it is
what turns "no bit of `a` below `n` is set" into "`a = 0`".  Drop it and the read-off is still
correct — it is the SPEC's right-hand side that becomes wrong, which is precisely what §12.4's
`dj_N_refuted_holds` witnesses at `n = 1, a = 2`.
-/

/-! ## §1. The left-fold operator product -/

/-- `prodAsc M n = M (n−1) · … · M 0` — the ASCENDING product, in which `M 0` acts FIRST.
    This is the shape `Circ.instantiate`'s `unrollAsc` lowers to. -/
noncomputable def prodAsc {dim : Nat} (M : Nat → Square dim) : Nat → Square dim
  | 0 => 1
  | k + 1 => M k * prodAsc M k

@[simp] theorem prodAsc_zero {dim : Nat} (M : Nat → Square dim) : prodAsc M 0 = 1 := rfl

theorem prodAsc_succ {dim : Nat} (M : Nat → Square dim) (k : Nat) :
    prodAsc M (k + 1) = M k * prodAsc M k := rfl

/-- A matrix commuting with every factor commutes with the product. -/
theorem prodAsc_comm {dim : Nat} (M : Nat → Square dim) (A : Square dim) :
    ∀ n, (∀ k, k < n → M k * A = A * M k) → prodAsc M n * A = A * prodAsc M n := by
  intro n
  induction n with
  | zero => intro _; rw [prodAsc_zero, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
      intro h
      rw [prodAsc_succ, Matrix.mul_assoc, ih (fun j hj => h j (by omega)),
        ← Matrix.mul_assoc, h k (by omega), Matrix.mul_assoc]

/-! ## §2. The three per-wire families, and the sandwich identity -/

noncomputable def hMat (dim : Nat) : Nat → Square dim :=
  fun k => uc_eval (BaseUCom.H k : BaseUCom dim)
noncomputable def zMat (dim a : Nat) : Nat → Square dim :=
  fun k => if a.testBit k then uc_eval (BaseUCom.Z k : BaseUCom dim) else 1
noncomputable def xMat (dim a : Nat) : Nat → Square dim :=
  fun k => if a.testBit k then uc_eval (BaseUCom.X k : BaseUCom dim) else 1

theorem hMat_comm (dim j k : Nat) (h : j ≠ k) : hMat dim j * hMat dim k = hMat dim k * hMat dim j :=
  pad_u_disjoint_comm' dim j k _ _ h

theorem hMat_comm_zMat (dim a j k : Nat) (h : j ≠ k) :
    hMat dim j * zMat dim a k = zMat dim a k * hMat dim j := by
  unfold hMat zMat
  by_cases hb : a.testBit k
  · rw [if_pos hb]; exact pad_u_disjoint_comm' dim j k _ _ h
  · rw [if_neg hb, Matrix.mul_one, Matrix.one_mul]

theorem zMat_comm_hMat (dim a j k : Nat) (h : j ≠ k) :
    zMat dim a j * hMat dim k = hMat dim k * zMat dim a j :=
  (hMat_comm_zMat dim a k j (Ne.symm h)).symm

/-- **★ ONE WIRE: `H · Z^{aᵢ} · H = X^{aᵢ}`.**  Both arms already exist in `Core/PadAction`. -/
theorem hzh_one (dim a k : Nat) (hk : k < dim) :
    hMat dim k * zMat dim a k * hMat dim k = xMat dim a k := by
  unfold hMat zMat xMat
  by_cases hb : a.testBit k
  · rw [if_pos hb, if_pos hb, Matrix.mul_assoc]
    exact H_Z_H_eq_X
  · rw [if_neg hb, if_neg hb, Matrix.mul_one]
    exact H_H_eq_one dim k hk

/-- **★★★★★ THE BAND SANDWICH, AT AN ABSTRACT WIDTH.**  `(∏H) · (∏Z^{aᵢ}) · (∏H) = ∏X^{aᵢ}`.

    ⚠ This is where "the state is a PRODUCT throughout" becomes a theorem rather than a picture:
    the argument is entirely a commutation of DISJOINT single-wire pads, and no `2ⁿ`-term sum is
    ever written down. -/
theorem hband_sandwich (dim a : Nat) : ∀ n, n ≤ dim →
    prodAsc (hMat dim) n * prodAsc (zMat dim a) n * prodAsc (hMat dim) n
      = prodAsc (xMat dim a) n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ k ih =>
      intro hk
      have hkd : k < dim := by omega
      have cHb : prodAsc (hMat dim) k * hMat dim k = hMat dim k * prodAsc (hMat dim) k :=
        prodAsc_comm _ _ k (fun j hj => hMat_comm dim j k (by omega))
      have cHz : prodAsc (hMat dim) k * zMat dim a k = zMat dim a k * prodAsc (hMat dim) k :=
        prodAsc_comm _ _ k (fun j hj => hMat_comm_zMat dim a j k (by omega))
      have cZh : prodAsc (zMat dim a) k * hMat dim k = hMat dim k * prodAsc (zMat dim a) k :=
        prodAsc_comm _ _ k (fun j hj => zMat_comm_hMat dim a j k (by omega))
      rw [prodAsc_succ, prodAsc_succ, prodAsc_succ]
      calc (hMat dim k * prodAsc (hMat dim) k) * (zMat dim a k * prodAsc (zMat dim a) k)
              * (hMat dim k * prodAsc (hMat dim) k)
          = hMat dim k * ((prodAsc (hMat dim) k * zMat dim a k) * prodAsc (zMat dim a) k)
              * (hMat dim k * prodAsc (hMat dim) k) := by
            simp only [Matrix.mul_assoc]
        _ = hMat dim k * zMat dim a k
              * ((prodAsc (hMat dim) k * (prodAsc (zMat dim a) k * hMat dim k))
                  * prodAsc (hMat dim) k) := by
            rw [cHz]; simp only [Matrix.mul_assoc]
        _ = hMat dim k * zMat dim a k
              * (((prodAsc (hMat dim) k * hMat dim k) * prodAsc (zMat dim a) k)
                  * prodAsc (hMat dim) k) := by
            rw [cZh]; simp only [Matrix.mul_assoc]
        _ = (hMat dim k * zMat dim a k * hMat dim k)
              * (prodAsc (hMat dim) k * prodAsc (zMat dim a) k * prodAsc (hMat dim) k) := by
            rw [cHb]; simp only [Matrix.mul_assoc]
        _ = xMat dim a k * prodAsc (xMat dim a) k := by
            rw [hzh_one dim a k hkd, ih (by omega)]

/-! ## §3. The ORACLE collapses to the `Z`-product on the `|−⟩` eigenspace -/

/-- The oracle's own per-wire family: a `CNOT` into the target `c` exactly where bit `k` of the
    secret is set. -/
noncomputable def oMat (dim a c : Nat) : Nat → Square dim :=
  fun k => if a.testBit k then uc_eval (BaseUCom.CNOT k c : BaseUCom dim) else 1

/-- ★★★★★ **THE ORACLE *IS* THE `Z`-PRODUCT, ON THE `|−⟩` EIGENSPACE.**  ∀ width — the induction
    never leaves the operator level, which is the whole point. -/
theorem oracle_eq_zprod (dim a c : Nat) (hc : c < dim) : ∀ n, (∀ k, k < n → k < dim ∧ k ≠ c) →
    prodAsc (oMat dim a c) n * minusProj c dim = prodAsc (zMat dim a) n * minusProj c dim := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
      intro hne
      obtain ⟨hkd, hkc⟩ := hne k (by omega)
      have hAP : prodAsc (zMat dim a) k * minusProj c dim
          = minusProj c dim * prodAsc (zMat dim a) k := by
        refine prodAsc_comm _ _ k (fun j hj => ?_)
        unfold zMat
        by_cases hb : a.testBit j
        · rw [if_pos hb]; exact pad_comm_minusProj dim j c (hne j (by omega)).2 _
        · rw [if_neg hb, Matrix.one_mul, Matrix.mul_one]
      have hstep : oMat dim a c k * minusProj c dim = zMat dim a k * minusProj c dim := by
        unfold oMat zMat
        by_cases hb : a.testBit k
        · rw [if_pos hb, if_pos hb]
          exact cnot_minusProj dim k c hkd hc hkc
        · rw [if_neg hb, if_neg hb]
      calc prodAsc (oMat dim a c) (k + 1) * minusProj c dim
          = oMat dim a c k * (prodAsc (oMat dim a c) k * minusProj c dim) := by
            rw [prodAsc_succ, Matrix.mul_assoc]
        _ = oMat dim a c k * (prodAsc (zMat dim a) k * minusProj c dim) := by
            rw [ih (fun j hj => hne j (by omega))]
        _ = (oMat dim a c k * minusProj c dim) * prodAsc (zMat dim a) k := by
            rw [hAP, Matrix.mul_assoc]
        _ = (zMat dim a k * minusProj c dim) * prodAsc (zMat dim a) k := by rw [hstep]
        _ = zMat dim a k * (prodAsc (zMat dim a) k * minusProj c dim) := by
            rw [Matrix.mul_assoc, ← hAP]
        _ = prodAsc (zMat dim a) (k + 1) * minusProj c dim := by
            rw [prodAsc_succ, Matrix.mul_assoc]

/-! ## §4. The `X`-product writes the secret onto the input band -/

/-- The band assignment after `∏ X^{aᵢ}`: bits `< n` are XOR-ed with the secret. -/
def bandAssign (a : Nat) (f : Nat → Bool) (n : Nat) : Nat → Bool :=
  fun j => if j < n then xor (f j) (a.testBit j) else f j

theorem bandAssign_zero (a : Nat) (f : Nat → Bool) : bandAssign a f 0 = f := by
  funext j; simp [bandAssign]

/-- ★ `∏_{k<n} X^{aₖ}` on a `|−⟩`-carrying state writes the secret's low `n` bits. -/
theorem xprod_minusAt (dim a c : Nat) : ∀ n, (∀ k, k < n → k < dim ∧ k ≠ c) →
    ∀ f : Nat → Bool,
      prodAsc (xMat dim a) n * minusAt dim c f = minusAt dim c (bandAssign a f n) := by
  intro n
  induction n with
  | zero => intro _ f; rw [prodAsc_zero, Matrix.one_mul, bandAssign_zero]
  | succ k ih =>
      intro hk f
      obtain ⟨hkd, hkc⟩ := hk k (by omega)
      rw [prodAsc_succ, Matrix.mul_assoc, ih (fun j hj => hk j (by omega)) f]
      unfold xMat
      by_cases hb : a.testBit k
      · rw [if_pos hb, x_minusAt dim k c hkd hkc]
        congr 1
        funext j
        by_cases hj : j = k
        · subst hj
          rw [update_eq]
          simp [bandAssign, hb]
        · rw [update_neq _ k j _ hj]
          simp only [bandAssign]
          by_cases hjk : j < k
          · rw [if_pos hjk, if_pos (by omega)]
          · rw [if_neg hjk, if_neg (by omega)]
      · rw [if_neg hb, Matrix.one_mul]
        congr 1
        funext j
        simp only [bandAssign]
        by_cases hjk : j < k
        · rw [if_pos hjk, if_pos (by omega)]
        · rw [if_neg hjk]
          by_cases hj : j = k
          · subst hj; rw [if_pos (by omega)]; simp [hb]
          · rw [if_neg (by omega)]

/-! ## §5. The joint readout BAND -/

/-- The lowered `Circ.mzInto i r` cell: measure `i` INTO slot `r`, then reset `i` under `r`. -/
-- ★★ THE CELL LOST ITS COPY.  It was
--   `meas i cskip cskip ⨾ meas i (CNOT i r ⨾ X i) cskip`
-- — a bare collapse of qubit `i`, then a RE-MEASUREMENT of the same wire guarding a `CNOT` that
-- copied the outcome onto record wire `r`.  The lowering now honours `measure`'s record index, so
-- the measurement writes `r` itself and the second `meas` guards on `r`.  One fewer Clifford and
-- one fewer layer per released qubit; both were re-measured in §R.
noncomputable def recCellCom (dim i r : Nat) : BaseCom dim :=
  Com.useq (Com.meas i (Com.embedU (BaseUCom.X r)) Com.cskip)
    (Com.meas r (Com.embedU (BaseUCom.X i)) Com.cskip)

/-- The assignment after the first `n` cells of the readout band. -/
def recBandAssign (f : Nat → Bool) (rec : Nat) : Nat → (Nat → Bool)
  | 0 => f
  | k + 1 => recStep (recBandAssign f rec k) k (rec + k)

/-- Outside the touched set — the input band `[0,n)` and the record band `{rec+i : i<n}` — the
    assignment is unchanged. -/
theorem recBandAssign_unchanged (f : Nat → Bool) (rec : Nat) : ∀ n, n ≤ rec → ∀ j,
    ¬ j < n → (∀ i, i < n → j ≠ rec + i) → recBandAssign f rec n j = f j := by
  intro n
  induction n with
  | zero => intro _ j _ _; rfl
  | succ k ih =>
      intro hk j hj hji
      show recStep (recBandAssign f rec k) k (rec + k) j = f j
      show update (update (recBandAssign f rec k) (rec + k) _) k false j = f j
      rw [update_neq _ k j false (by omega), update_neq _ (rec + k) j _ (hji k (by omega))]
      exact ih (by omega) j (by omega) (fun i hi => hji i (by omega))

/-- ★ The input band is RESET — this is `A1`. -/
theorem recBandAssign_input (f : Nat → Bool) (rec : Nat) : ∀ n, n ≤ rec → ∀ j, j < n →
    recBandAssign f rec n j = false := by
  intro n
  induction n with
  | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro hk j hj
      show update (update (recBandAssign f rec k) (rec + k) _) k false j = false
      by_cases hjk : j = k
      · subst hjk; rw [update_eq]
      · rw [update_neq _ k j false hjk, update_neq _ (rec + k) j _ (by omega)]
        exact ih (by omega) j (by omega)

/-- ★★ The record band picks up the input band — this is what `S` reads. -/
theorem recBandAssign_rec (f : Nat → Bool) (rec : Nat) : ∀ n, n ≤ rec → ∀ i, i < n →
    recBandAssign f rec n (rec + i) = xor (f (rec + i)) (f i) := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro hk i hi
      show update (update (recBandAssign f rec k) (rec + k)
          (xor (recBandAssign f rec k (rec + k)) (recBandAssign f rec k k))) k false (rec + i)
            = xor (f (rec + i)) (f i)
      rw [update_neq _ k (rec + i) false (by omega)]
      by_cases hik : i = k
      · subst hik
        rw [update_eq,
          recBandAssign_unchanged f rec i (by omega) (rec + i) (by omega) (fun j hj => by omega),
          recBandAssign_unchanged f rec i (by omega) i (by omega) (fun j hj => by omega)]
      · rw [update_neq _ (rec + k) (rec + i) _ (by omega)]
        exact ih (by omega) i (by omega)

/-- **★★★★★ THE JOINT READOUT BAND, AT AN ABSTRACT WIDTH.**  ∀ `dim`, ∀ band base, ∀ width. -/
theorem recBand_minusAt (dim c rec : Nat) : ∀ n, n ≤ rec →
    (∀ i, i < n → i < dim ∧ rec + i < dim ∧ i ≠ rec + i ∧ i ≠ c ∧ rec + i ≠ c) →
    ∀ f : Nat → Bool, (∀ i, i < n → f (rec + i) = false) →
      c_eval ((List.range n).foldl (fun acc k => Com.useq acc (recCellCom dim k (rec + k))) Com.cskip)
          (minusAt dim c f * (minusAt dim c f)ᴴ)
        = minusAt dim c (recBandAssign f rec n)
            * (minusAt dim c (recBandAssign f rec n))ᴴ := by
  intro n
  induction n with
  | zero => intro _ _ f _; rfl
  | succ k ih =>
      intro hkr0 hw f hclear
      obtain ⟨hkd, hrkd, hkr, hkc, hrkc⟩ := hw k (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        BaseCom.c_eval_useq,
        ih (by omega) (fun i hi => hw i (by omega)) f (fun i hi => hclear i (by omega))]
      show c_eval (recCellCom dim k (rec + k)) _ = _
      -- ★★ THE |0> CONTRACT, DISCHARGED CELL BY CELL.  Slot `rec + k` is still clear when cell `k`
      -- runs: the earlier cells wrote slots `rec + j` for `j < k` and cleared qubits `j < k`, and
      -- `rec + k` is neither.  `recBandAssign_unchanged` is exactly that statement, and it already
      -- existed — the record migration is what made it load-bearing.
      have hslot : recBandAssign f rec k (rec + k) = false := by
        rw [recBandAssign_unchanged f rec k (by omega) (rec + k) (by omega)
              (fun i hi => by omega)]
        exact hclear k (by omega)
      rw [recCellCom, recCell_minusAt dim k (rec + k) c hkd hrkd hkr hkc hrkc _ hslot]
      rfl

/-! ## §6. The syntactic bridge: what the elaborated program lowers TO -/

/-- The EQUATIONAL companion of `FormalRV.QParamSpec.lower_unrollAsc` — it names the term. -/
theorem lower_unrollAsc_eq {dim : Nat} {aenv : ArrEnv} {g : Nat → Circ} {cell : Nat → BaseCom dim}
    {env : VarEnv} {off : Nat}
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k)) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
          = some ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [FormalRV.QParam.unrollAsc_succ, FormalRV.QParamSpec.lower_seq_eq aenv ih (hg k),
        List.range_succ, List.foldl_append]
      rfl

/-- A fold of conjugations is conjugation by the ascending product. -/
theorem c_eval_foldl_conj {dim : Nat} (cell : Nat → BaseCom dim) (mat : Nat → Square dim)
    (h : ∀ (k : Nat) (ρ : DensityMat dim), c_eval (cell k) ρ = mat k * ρ * (mat k)ᴴ) :
    ∀ (n : Nat) (ρ : DensityMat dim),
      c_eval ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) ρ
        = prodAsc mat n * ρ * (prodAsc mat n)ᴴ := by
  intro n
  induction n with
  | zero => intro ρ; show ρ = _; simp [prodAsc]
  | succ k ih =>
      intro ρ
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        BaseCom.c_eval_useq, ih, h k, prodAsc_succ, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- A conjugation channel on a pure state stays pure. -/
theorem conj_pure {dim : Nat} (M : Square dim) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    M * (ψ * ψᴴ) * Mᴴ = (M * ψ) * (M * ψ)ᴴ := conj_outer_product M ψ

/-! ### The three elaborated bands, lowered EQUATIONALLY -/

/-- ★★★★★ The `H` band, over an **ARBITRARY** gadget environment.

⚠⚠ `djGenv` was never a real dependency of this proof — an `H` band contains no calls, so nothing
here can look a gadget up.  It was hardcoded only because this file had one environment.
`Corpus/DJ/10_DJ.prog` parses to a DIFFERENT `GadgetEnv`, and without this generalisation the
corpus row would have had to copy the proof (`one-canonical-proof-path-no-second-rail`). -/
theorem hBand_lower_gen {dim : Nat} (genv : GadgetEnv) (env : VarEnv) (g : Nat) (nE : GExpr)
    (off : Nat) :
    (elabAt genv [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom [] dim env off
      = some ((List.range (nE.eval env [])).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (off + (0 + k))))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  exact lower_unrollAsc_eq (fun k => by rw [FormalRV.QParam.elab_H]; rfl) _

/-- The `H` band `forRange i ∈ [0,n) (H i)`, at this file's environment. -/
theorem hBand_lower_eq {dim : Nat} (env : VarEnv) (g : Nat) (nE : GExpr) (off : Nat) :
    (elabAt djGenv [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom [] dim env off
      = some ((List.range (nE.eval env [])).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (off + (0 + k))))) Com.cskip) :=
  hBand_lower_gen djGenv env g nE off

/-- The DJ oracle `forRange i ∈ [0,n) (ite (testBit a i) (CX i n) skip)`. -/
theorem djOracle_lower_eq {dim : Nat} (env : VarEnv) (f : Nat) (nE aE : GExpr) (off : Nat) :
    (elabAt djGenv [] (f + 4) env
        (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off
      = some ((List.range (nE.eval env [])).foldl
          (fun acc k => Com.useq acc
            (if (aE.eval env []).testBit (0 + k)
             then Com.embedU (BaseUCom.CNOT (off + (0 + k)) (off + nE.eval env []))
             else Com.cskip)) Com.cskip) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := djOracle_defines
  show ((elabAt djGenv [] (f + 1 + 1 + 1 + 1) env
      (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off) = _
  rw [FormalRV.QParam.elab_call_idM djGenv [] (f + 1 + 1 + 1) env hfind [nE, aE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((elabAt djGenv [] (f + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.ite (GPred.testBit (.lit (aE.eval env [])) (.var "i"))
          (Circ.CX (.var "i") (.lit (nE.eval env []))) Circ.skip))).toBaseCom [] dim env off) = _
  rw [FormalRV.QParam.elab_forRange]
  exact lower_unrollAsc_eq (fun k => by
    rw [FormalRV.QParam.elab_ite]
    by_cases hb : (aE.eval env []).testBit (0 + k)
    · rw [show (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
            (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = true from by
        show Nat.testBit (aE.eval env []) (0 + k) = true
        exact hb]
      rw [if_pos rfl, if_pos hb, FormalRV.QParam.elab_CX]
      rfl
    · rw [show (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
            (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = false from by
        show Nat.testBit (aE.eval env []) (0 + k) = false
        simpa using hb]
      rw [if_neg (by simp), if_neg hb, FormalRV.QParam.elab_skip]
      rfl) _

/-- ★★★★★ The readout band, over an **ARBITRARY** gadget environment AND an arbitrary record-base
expression.

⚠⚠ `Corpus/DJ/10_DJ.prog` needs BOTH generalisations.  Its header is `program dj[q: n + 1, c: n]`
where this file's is `program[q: rec + n, c: n]`, and the parser bakes the record base into the
parsed term — so the corpus program measures into `(n + 1) + i` where this one measures into
`(rec + n) + i`.  See `CorpusDJ` §2: the two BODIES are character-identical and the two parses are
still not the same term.

⚠ `hrb` is what the original's closing `rfl` was silently using: the base expression must not
mention the loop binder.  At `rec + n` and at `n + 1` alike it holds, but it is a REAL side
condition — a base that mentioned `i` would make the record index move with the cell. -/
theorem recordBand_lower_gen {dim : Nat} (genv : GadgetEnv) (env : VarEnv) (g : Nat) (rb : GExpr)
    (hrb : ∀ m : Nat, rb.eval (("i", m) :: env) [] = rb.eval env []) :
    (elabAt genv [] (g + 5) env
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (rb.add (.var "i"))))).toBaseCom [] dim env 0
      = some ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc (recCellCom dim k (rb.eval env [] + k))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  rw [lower_unrollAsc_eq (cell := fun k =>
        recCellCom dim (0 + (0 + k)) (rb.eval env [] + (0 + k))) (fun k => by
    rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    have hb : (rb.add (GExpr.var "i")).eval
          (("i", (GExpr.lit 0).eval env [] + k) :: env) []
        = rb.eval env [] + ((GExpr.lit 0).eval env [] + k) := by
      show rb.eval (("i", (GExpr.lit 0).eval env [] + k) :: env) []
            + (GExpr.var "i").eval (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = _
      rw [hrb]
      rfl
    rw [hb]
    rfl) _]
  simp only [Nat.zero_add]
  rfl

/-- The joint readout band `forRange i ∈ [0,n) (mzInto i (rec+i))`, at offset `0`.
    ⚠ Stated at DJ's own binder names: the record base `GExpr` must not mention the loop binder,
    and `"rec" ≠ "i"`, `"n" ≠ "i"` are what make that hold by `rfl` here.
    ⚠ The base expression is `rec + n` (`djRecBase`), not `rec` — 2026-08-17. -/
theorem recordBand_lower_eq {dim : Nat} (env : VarEnv) (g : Nat) :
    (elabAt djGenv [] (g + 5) env
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i")
            (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom [] dim env 0
      = some ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc (recCellCom dim k (djRecBase env + k))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  rw [lower_unrollAsc_eq (cell := fun k =>
        -- ⚠ the QUBIT index carries the offset, the RECORD index does not — that asymmetry is the
        -- lowering's, and writing `0 + …` on the record here would simply not be the emitted term.
        recCellCom dim (0 + (0 + k)) (djRecBase env + (0 + k))) (fun k => by
    rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
      FormalRV.QParam.elab_X]
    rfl) _]
  simp only [Nat.zero_add]
  rfl

/-! ### Normalised forms at DJ's own offset `0` -/

theorem hBand_lower_eq0 {dim : Nat} (env : VarEnv) (g : Nat) :
    (elabAt djGenv [] (g + 2) env
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))).toBaseCom [] dim env 0
      = some ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip) := by
  rw [hBand_lower_eq env g (.var "n") 0]
  simp only [Nat.zero_add]
  rfl

theorem djOracle_lower_eq0 {dim : Nat} (env : VarEnv) (f : Nat) :
    (elabAt djGenv [] (f + 4) env
        (Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM)).toBaseCom [] dim env 0
      = some ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc
            (if (djA env).testBit k
             then Com.embedU (BaseUCom.CNOT k (djN env)) else Com.cskip)) Com.cskip) := by
  rw [djOracle_lower_eq env f (.var "n") (.var "a") 0]
  simp only [Nat.zero_add]
  rfl

/-! ## §7. THE WHOLE PROGRAM: lowering, channel, and the Born read-off -/

/-- The six components of the lowered Deutsch–Jozsa program, at an ABSTRACT `dim` and `env`. -/
theorem djProg_lower_eq {dim : Nat} (env : VarEnv) :
    (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0
      = some (Com.useq
          ((List.range (djN env)).foldl
            (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
          (Com.useq (Com.embedU (BaseUCom.X (djN env)))
            (Com.useq (Com.embedU (BaseUCom.H (djN env)))
              (Com.useq
                ((List.range (djN env)).foldl
                  (fun acc k => Com.useq acc
                    (if (djA env).testBit k
                     then Com.embedU (BaseUCom.CNOT k (djN env)) else Com.cskip)) Com.cskip)
                (Com.useq
                  ((List.range (djN env)).foldl
                    (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
                  ((List.range (djN env)).foldl
                    (fun acc k => Com.useq acc (recCellCom dim k (djRecBase env + k)))
                    Com.cskip)))))) := by
  show ((elabAt djGenv [] 64 env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.X (.var "n") ⨾ Circ.H (.var "n")
        ⨾ Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom
    [] dim env 0) = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  have hX : (elabAt djGenv [] 62 env (Circ.X (.var "n"))).toBaseCom [] dim env 0
      = some (Com.embedU (BaseUCom.X (djN env))) := by
    rw [FormalRV.QParam.elab_X]
    show some (Com.embedU (BaseUCom.X (0 + (GExpr.var "n").eval env []))) = _
    simp only [Nat.zero_add]
    rfl
  have hH : (elabAt djGenv [] 61 env (Circ.H (.var "n"))).toBaseCom [] dim env 0
      = some (Com.embedU (BaseUCom.H (djN env))) := by
    rw [FormalRV.QParam.elab_H]
    show some (Com.embedU (BaseUCom.H (0 + (GExpr.var "n").eval env []))) = _
    simp only [Nat.zero_add]
    rfl
  exact FormalRV.QParamSpec.lower_seq_eq [] (hBand_lower_eq0 env 61)
    (FormalRV.QParamSpec.lower_seq_eq [] hX
      (FormalRV.QParamSpec.lower_seq_eq [] hH
        (FormalRV.QParamSpec.lower_seq_eq [] (djOracle_lower_eq0 env 56)
          (FormalRV.QParamSpec.lower_seq_eq [] (hBand_lower_eq0 env 57)
            (recordBand_lower_eq env 54)))))

/-- `X n` then `H n` on the all-zero state prepares `|−⟩` on the target. -/
theorem xh_prepares_minus (dim n : Nat) (hn : n < dim) (f : Nat → Bool) (hf : f n = false) :
    uc_eval (BaseUCom.H n : BaseUCom dim) * (uc_eval (BaseUCom.X n : BaseUCom dim)
        * f_to_vec dim f) = minusAt dim n f := by
  rw [f_to_vec_X_uc_eval dim n hn, hf, f_to_vec_H_uc_eval dim n hn, update_eq, update_idem,
    update_idem]
  simp only [Bool.not_false, if_true]
  rfl

/-- ★★★★★★ **THE FRONT.**  Every `H`, the `X`, and the whole oracle, on `|0…0⟩`, at ABSTRACT `n`
    and ABSTRACT secret `a` — and the result is a `|−⟩` on the target with the SECRET written on
    the input band.

    ★ No `2ⁿ`-term sum is written anywhere: the oracle is collapsed to the `Z`-product by
    `oracle_eq_zprod` at the OPERATOR level, and the two `H` bands then meet it as
    `H · Z^{aᵢ} · H = X^{aᵢ}` per wire. -/
theorem dj_front_vector (dim n a : Nat) (hn : n < dim) :
    prodAsc (hMat dim) n *
      (prodAsc (oMat dim a n) n *
        (uc_eval (BaseUCom.H n : BaseUCom dim) *
          (uc_eval (BaseUCom.X n : BaseUCom dim) *
            (prodAsc (hMat dim) n * f_to_vec dim (fun _ => false)))))
      = minusAt dim n (bandAssign a (fun _ => false) n) := by
  have hBX : prodAsc (hMat dim) n * uc_eval (BaseUCom.X n : BaseUCom dim)
      = uc_eval (BaseUCom.X n : BaseUCom dim) * prodAsc (hMat dim) n :=
    prodAsc_comm _ _ n (fun j hj => pad_u_disjoint_comm' dim j n _ _ (by omega))
  have hBH : prodAsc (hMat dim) n * uc_eval (BaseUCom.H n : BaseUCom dim)
      = uc_eval (BaseUCom.H n : BaseUCom dim) * prodAsc (hMat dim) n :=
    prodAsc_comm _ _ n (fun j hj => pad_u_disjoint_comm' dim j n _ _ (by omega))
  have hBP : prodAsc (hMat dim) n * minusProj n dim
      = minusProj n dim * prodAsc (hMat dim) n :=
    prodAsc_comm _ _ n (fun j hj => pad_comm_minusProj dim j n (by omega) _)
  -- move the FIRST band out past `X n` and `H n` (disjoint wires)
  rw [← Matrix.mul_assoc (uc_eval (BaseUCom.X n : BaseUCom dim)), ← hBX, Matrix.mul_assoc,
    ← Matrix.mul_assoc (uc_eval (BaseUCom.H n : BaseUCom dim)), ← hBH, Matrix.mul_assoc,
    xh_prepares_minus dim n hn _ rfl]
  -- insert the `|−⟩` projector, collapse the oracle, then apply the sandwich
  have hins : prodAsc (hMat dim) n * minusAt dim n (fun _ => false)
      = minusProj n dim * (prodAsc (hMat dim) n * minusAt dim n (fun _ => false)) := by
    conv_lhs => rw [← minusProj_minusAt dim n hn (fun _ => false)]
    rw [← Matrix.mul_assoc, hBP, Matrix.mul_assoc]
  rw [show prodAsc (oMat dim a n) n
        * (prodAsc (hMat dim) n * minusAt dim n (fun _ => false))
      = prodAsc (zMat dim a) n * (prodAsc (hMat dim) n * minusAt dim n (fun _ => false)) from by
    conv_lhs => rw [hins]
    conv_rhs => rw [hins]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      oracle_eq_zprod dim a n hn n (fun k hk => ⟨by omega, by omega⟩)]
    simp only [Matrix.mul_assoc]]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hband_sandwich dim a n (by omega),
    xprod_minusAt dim a n n (fun k hk => ⟨by omega, by omega⟩)]

/-! ## §8. `S_holds` -/

/-- The final basis assignment: the secret's low `n` bits, moved onto the record band.
    ⚠ The band base is `djRecBase env`; `recBandAssign` still takes it as a PARAMETER. -/
def djFinal (env : VarEnv) : Nat → Bool :=
  recBandAssign (bandAssign (djA env) (fun _ => false) (djN env)) (djRecBase env) (djN env)

/-- ★★★★★★ **THE WHOLE CHANNEL, OVER THE LOWERED FORM AND AN ARBITRARY RECORD BASE.**

⚠⚠ `dj_channel` below reads as though it depends on `djGenv`/`djProg`, but the dependency is ONE
rewrite: `djProg_lower_eq` turns `hC` into the explicit six-component `Com`, and every step after
that is about that `Com` alone.  Stated here over the lowered form directly, so a program that
lowers to the same shape at a DIFFERENT record base gets the same theorem —
`Corpus/DJ/10_DJ.prog` is exactly that program, with base `n + 1` where this file has `rec + n`
(`CorpusDJ` §2).

★ THE HYPOTHESES ARE THE NUMERIC CONTENT OF `dj_W`, nothing more: the band is non-empty, the target
wire fits, the record band sits STRICTLY above the data band, and it fits.  ⚠ `djN env < rb` must be
STRICT — at `rb = djN env` the first record slot IS the `|−⟩` wire and `recBand_minusAt`'s
`rec + i ≠ c` fails at `i = 0`. -/
theorem dj_channel_lowered (dim : Nat) (env : VarEnv) (rb : Nat)
    (hn : 0 < djN env) (hnd : djN env + 1 ≤ dim)
    (hlt : djN env < rb) (hfit : rb + djN env ≤ dim) :
    c_eval (Com.useq
        ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
        (Com.useq (Com.embedU (BaseUCom.X (djN env)))
          (Com.useq (Com.embedU (BaseUCom.H (djN env)))
            (Com.useq
              ((List.range (djN env)).foldl
                (fun acc k => Com.useq acc
                  (if (djA env).testBit k
                   then Com.embedU (BaseUCom.CNOT k (djN env)) else Com.cskip)) Com.cskip)
              (Com.useq
                ((List.range (djN env)).foldl
                  (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
                ((List.range (djN env)).foldl
                  (fun acc k => Com.useq acc (recCellCom dim k (rb + k))) Com.cskip))))))
      (pureOf dim (fun _ => false))
      = minusAt dim (djN env)
          (recBandAssign (bandAssign (djA env) (fun _ => false) (djN env)) rb (djN env))
        * (minusAt dim (djN env)
            (recBandAssign (bandAssign (djA env) (fun _ => false) (djN env)) rb (djN env)))ᴴ := by
  have hnlt : djN env < dim := by omega
  have hHB : ∀ ρ : DensityMat dim,
      c_eval ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip) ρ
        = prodAsc (hMat dim) (djN env) * ρ * (prodAsc (hMat dim) (djN env))ᴴ :=
    c_eval_foldl_conj _ (hMat dim) (fun _ _ => rfl) (djN env)
  have hOR : ∀ ρ : DensityMat dim,
      c_eval ((List.range (djN env)).foldl
          (fun acc k => Com.useq acc
            (if (djA env).testBit k
             then Com.embedU (BaseUCom.CNOT k (djN env)) else Com.cskip)) Com.cskip) ρ
        = prodAsc (oMat dim (djA env) (djN env)) (djN env) * ρ
            * (prodAsc (oMat dim (djA env) (djN env)) (djN env))ᴴ := by
    refine c_eval_foldl_conj _ (oMat dim (djA env) (djN env)) (fun k ρ => ?_) (djN env)
    unfold oMat
    by_cases hb : (djA env).testBit k
    · rw [if_pos hb, if_pos hb]; rfl
    · rw [if_neg hb, if_neg hb]; show ρ = _; simp
  simp only [BaseCom.c_eval_useq, BaseCom.c_eval_embedU]
  -- ⚠ every rewrite is given its arguments EXPLICITLY: the chain is nested five deep and `rw`
  -- otherwise fires outside-in, on the wrong band.
  set v0 := f_to_vec dim (fun _ => false) with hv0
  set B := prodAsc (hMat dim) (djN env) with hB
  set O := prodAsc (oMat dim (djA env) (djN env)) (djN env) with hO
  set Xn := uc_eval (BaseUCom.X (djN env) : BaseUCom dim) with hXn
  set Hn := uc_eval (BaseUCom.H (djN env) : BaseUCom dim) with hHn
  rw [show pureOf dim (fun _ => false) = v0 * v0ᴴ from rfl,
    hHB (v0 * v0ᴴ), conj_pure B v0,
    conj_pure Xn (B * v0),
    conj_pure Hn (Xn * (B * v0)),
    hOR ((Hn * (Xn * (B * v0))) * (Hn * (Xn * (B * v0)))ᴴ),
    conj_pure O (Hn * (Xn * (B * v0))),
    hHB ((O * (Hn * (Xn * (B * v0)))) * (O * (Hn * (Xn * (B * v0))))ᴴ),
    conj_pure B (O * (Hn * (Xn * (B * v0)))),
    dj_front_vector dim (djN env) (djA env) hnlt]
  -- ★★ THE RECORD BAND IS CLEAR WHEN THE READOUT STARTS, and it has to be SAID.  The state
  -- reaching the band is `minusAt dim n (bandAssign a (fun _ => false) n)`, and `bandAssign` only
  -- touches wires `< n`; with `n < rb` every slot `rb + i` is still `false`.
  exact recBand_minusAt dim (djN env) rb (djN env) (by omega)
    (fun i hi => ⟨by omega, by omega, by omega, by omega, by omega⟩) _
    (fun i hi => by simp [bandAssign]; omega)

/-- ★★★★★★ **THE WHOLE CHANNEL, AT ABSTRACT `dim`, `n`, `a`, `rec`** — this file's program, as the
    lowered-form theorem at its own record base.  `djFinal` IS
    `recBandAssign (bandAssign …) (djRecBase env) (djN env)` by definition, so nothing adapts. -/
theorem dj_channel (dim : Nat) (env : VarEnv) (hw : dj_W dim env) (C : BaseCom dim)
    (hC : (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C) :
    c_eval C (pureOf dim (fun _ => false))
      = minusAt dim (djN env) (djFinal env) * (minusAt dim (djN env) (djFinal env))ᴴ := by
  obtain ⟨hn, hnd, hrd, hnr, _ha⟩ := (dj_W_eq dim env).mp hw
  have hrb : djRecBase env = djRec env + djN env := rfl
  rw [djProg_lower_eq (dim := dim) env] at hC
  have hCe := Option.some_inj.mp hC
  subst hCe
  exact dj_channel_lowered dim env (djRecBase env) hn hnd (by omega) (by omega)

/-- The record band reads the secret's bits. -/
theorem djFinal_rec (dim : Nat) (env : VarEnv) (hw : dj_W dim env) (i : Nat) (hi : i < djN env) :
    djFinal env (djRecBase env + i) = (djA env).testBit i := by
  obtain ⟨hn, hnd, hrd, hnr, _⟩ := (dj_W_eq dim env).mp hw
  have hrb : djRecBase env = djRec env + djN env := rfl
  rw [djFinal, recBandAssign_rec _ _ (djN env) (by omega) i hi]
  have h1 : bandAssign (djA env) (fun _ => false) (djN env) (djRecBase env + i) = false := by
    simp only [bandAssign]
    rw [if_neg (by omega)]
  have h2 : bandAssign (djA env) (fun _ => false) (djN env) i = (djA env).testBit i := by
    simp only [bandAssign]
    rw [if_pos hi]
    simp
  rw [h1, h2, Bool.false_xor]

/-- ★★★★★★ **DISCHARGED — `DJObligations.S_holds`.**  ∀ `dim`, ∀ `env`, at every `W`-admitted
    point: the record band reads all-zero with probability `1` when the secret is `0`, and with
    probability `0` otherwise. -/
theorem dj_S_holds (dim : Nat) (env : VarEnv) (hw : dj_W dim env) (C : BaseCom dim)
    (hC : (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C) :
    dj_S dim env C := by
  have hw' := hw
  obtain ⟨hn, hnd, hrd, hnr, ha⟩ := (dj_W_eq dim env).mp hw
  have hrb : djRecBase env = djRec env + djN env := rfl
  show probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env) (djN env) = _
  rw [dj_channel dim env hw' C hC,
    probAllRecordsZero_minusAt dim (djRecBase env) (djN env) (djN env) (by omega)
      (fun i hi => by omega) (fun i hi => by omega)]
  have hcond : ((List.range (djN env)).all (fun i => ! djFinal env (djRecBase env + i)) = true)
      ↔ djA env = 0 := by
    constructor
    · intro hall
      by_contra h0
      obtain ⟨j, hj, hbj⟩ := djF_exists_set_bit (djA env) (djN env) h0 ha
      have := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
      rw [djFinal_rec dim env hw' j hj, hbj] at this
      exact Bool.noConfusion this
    · intro h0
      refine List.all_eq_true.mpr (fun j hj => ?_)
      rw [djFinal_rec dim env hw' j (List.mem_range.mp hj), h0]
      simp
  by_cases h0 : djA env = 0
  · rw [if_pos (hcond.mpr h0), if_pos h0]
  · rw [if_neg (fun hc => h0 (hcond.mp hc)), if_neg h0]

#verify_clean FormalRV.Examples.DJ.Spec.prodAsc_comm
#verify_clean FormalRV.Examples.DJ.Spec.hMat_comm
#verify_clean FormalRV.Examples.DJ.Spec.hMat_comm_zMat
#verify_clean FormalRV.Examples.DJ.Spec.zMat_comm_hMat
#verify_clean FormalRV.Examples.DJ.Spec.hzh_one
#verify_clean FormalRV.Examples.DJ.Spec.hband_sandwich
#verify_clean FormalRV.Examples.DJ.Spec.oracle_eq_zprod
#verify_clean FormalRV.Examples.DJ.Spec.bandAssign_zero
#verify_clean FormalRV.Examples.DJ.Spec.xprod_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.recBandAssign_unchanged
#verify_clean FormalRV.Examples.DJ.Spec.recBandAssign_input
#verify_clean FormalRV.Examples.DJ.Spec.recBandAssign_rec
#verify_clean FormalRV.Examples.DJ.Spec.recBand_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.lower_unrollAsc_eq
#verify_clean FormalRV.Examples.DJ.Spec.c_eval_foldl_conj
#verify_clean FormalRV.Examples.DJ.Spec.conj_pure
#verify_clean FormalRV.Examples.DJ.Spec.hBand_lower_eq
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_lower_eq
#verify_clean FormalRV.Examples.DJ.Spec.recordBand_lower_eq
#verify_clean FormalRV.Examples.DJ.Spec.hBand_lower_eq0
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_lower_eq0
#verify_clean FormalRV.Examples.DJ.Spec.djProg_lower_eq
#verify_clean FormalRV.Examples.DJ.Spec.xh_prepares_minus
#verify_clean FormalRV.Examples.DJ.Spec.dj_front_vector
#verify_clean FormalRV.Examples.DJ.Spec.dj_channel
#verify_clean FormalRV.Examples.DJ.Spec.djFinal_rec
#verify_clean FormalRV.Examples.DJ.Spec.dj_S_holds


/-! ### §12.7 `A_holds`, `N_moves_holds`, AND THE BUNDLE — EIGHT OF NINE

Both fall out of `§12.6`'s channel: `A` is three projector facts about `minusAt dim n (djFinal env)`,
and `N_moves` is `S_holds` INSTANTIATED at the two demo environments plus the `CB ≠ CC` conjunct
(which `S` does not imply, and which is what makes `N` a guard rather than a corollary).
-/

/-- A `Z`-basis projector ON the `|−⟩` wire keeps HALF the amplitude — it is not the identity. -/
theorem proj_minusAt_own (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    BaseUCom.proj c dim false * minusAt dim c f
      = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f c false) := by
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    proj_false_on_f_to_vec dim c hc, update_eq]
  simp

/-- …and the surviving weight is exactly `1/2`, not `1`. -/
theorem trace_half (dim : Nat) (g : Nat → Bool) :
    Matrix.trace (((Real.sqrt 2 / 2 : ℂ) • f_to_vec dim g)
        * ((Real.sqrt 2 / 2 : ℂ) • f_to_vec dim g)ᴴ) = 1 / 2 := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    show Matrix.trace (f_to_vec dim g * (f_to_vec dim g)ᴴ) = 1 from
      FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf dim g,
    star_sqrt2_half, mul_one, sqrt2_half_sq]

/-- ★★★★★ **DISCHARGED — `DJObligations.A_holds`.**  All three clauses, ∀ `dim`, ∀ `env`. -/
theorem dj_A_holds (dim : Nat) (env : VarEnv) (hw : dj_W dim env) : dj_A dim env := by
  have hw' := hw
  obtain ⟨hn, hnd, hrd, hnr, _ha⟩ := (dj_W_eq dim env).mp hw
  have hrb : djRecBase env = djRec env + djN env := rfl
  have hnlt : djN env < dim := by omega
  intro C hC
  rw [dj_channel dim env hw' C hC]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · -- A1: every input wire is back in |0⟩
    rw [conj_outer_product (BaseUCom.proj i dim false) (minusAt dim (djN env) (djFinal env)),
      proj_minusAt dim i (djN env) (by omega) (by omega) false (djFinal env),
      if_pos (by
        show djFinal env i = false
        exact recBandAssign_input _ _ (djN env) (by omega) i hi)]
  · -- A2: the target is in |−⟩
    rw [conj_outer_product (minusProj (djN env) dim) (minusAt dim (djN env) (djFinal env)),
      minusProj_minusAt dim (djN env) hnlt]
  · -- A3: …and it is NOT in |0⟩
    intro heq
    rw [conj_outer_product (BaseUCom.proj (djN env) dim false)
        (minusAt dim (djN env) (djFinal env)),
      proj_minusAt_own dim (djN env) hnlt (djFinal env)] at heq
    have h2 := trace_half dim (update (djFinal env) (djN env) false)
    rw [heq, trace_minusAt dim (djN env) hnlt (djFinal env)] at h2
    norm_num at h2

/-- ★★★★★ **DISCHARGED — `DJObligations.N_moves_holds`.** -/
theorem dj_N_moves_holds : dj_N_moves := by
  refine ⟨_, _, djProg_lower_eq (dim := 10) djEnvBalanced,
    djProg_lower_eq (dim := 10) djEnvConstant, ?_, ?_, ?_⟩
  · have hS := dj_S_holds 10 djEnvBalanced dj_W_is_satisfiable.1 _
      (djProg_lower_eq (dim := 10) djEnvBalanced)
    rw [dj_S, show djRecBase djEnvBalanced = 7 from rfl, show djN djEnvBalanced = 3 from rfl,
      show djA djEnvBalanced = 1 from rfl] at hS
    simpa using hS
  · have hS := dj_S_holds 10 djEnvConstant dj_W_is_satisfiable.2 _
      (djProg_lower_eq (dim := 10) djEnvConstant)
    rw [dj_S, show djRecBase djEnvConstant = 7 from rfl, show djN djEnvConstant = 3 from rfl,
      show djA djEnvConstant = 0 from rfl] at hS
    simpa using hS
  · -- ★ the two demos are DIFFERENT lowered programs: the balanced one carries one more
    -- operation, namely the single oracle `CNOT` that `a = 1` emits and `a = 0` does not
    intro h
    have hc : (21 : Nat) = 20 := congrArg (comOps (dim := 10)) h
    omega

/-- ★★★★★★ **THE BUNDLE, MODULO ONE FIELD.**  Eight of the nine `DJObligations` are now theorems;
    `R_depth_holds` is the only hypothesis left, and it is the ASAP-scheduler line — a RESOURCE
    obligation on the independent path, with no semantic content.

    ⇒ `djSpec (djObligations_of_R_depth h)` is a `GadgetSpec` for Deutsch–Jozsa under exactly that
    one assumption, so every §8 payoff theorem (`djSpec_S_on_the_circuit`, `djSpec_R_at_every_env`,
    `dj_decides_constancy`) now says something about the CIRCUIT and not only about a hypothesis. -/
def djObligations_of_R_depth (h : dj_R_depth) : DJObligations where
  lowers          := dj_lowers_holds
  loopsLive       := dj_loopsLive_holds
  loopsLiveSource := dj_loopsLiveSource_holds
  S_holds         := dj_S_holds
  A_holds         := dj_A_holds
  R_holds         := dj_R_holds
  R_depth_holds   := h
  N_moves_holds   := dj_N_moves_holds
  N_refuted       := dj_N_refuted_holds

/-- ★★★★★★ **THE PAYOFF, NOW ABOUT THE CIRCUIT.**  Under `dj_R_depth` alone: at every `W`-admitted
    parameter point the elaboration of `FormalRV.QParamSpec.Programs.dj` lowers, does at least one operation,
    and its record band reads all-zero with probability `1` iff `f_a` is CONSTANT — with ONE oracle
    query.  ∀ `dim`, ∀ `n`, ∀ `a`, ∀ `rec`. -/
theorem dj_decides_constancy_of_R_depth (h : dj_R_depth) (dim : Nat) (env : VarEnv)
    (hw : dj_W dim env) :
    ∃ C : BaseCom dim,
      (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C
        ∧ 0 < comOps C
        ∧ (probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env)
              (djN env) = 1
            ↔ ∀ x, djF (djN env) (djA env) x = false) := by
  obtain ⟨C, hC, hops⟩ := dj_lowers_holds dim env hw
  exact ⟨C, hC, hops, dj_decides_constancy (djObligations_of_R_depth h) dim env hw C hC⟩

#verify_clean FormalRV.Examples.DJ.Spec.proj_minusAt_own
#verify_clean FormalRV.Examples.DJ.Spec.trace_half
#verify_clean FormalRV.Examples.DJ.Spec.dj_A_holds
#verify_clean FormalRV.Examples.DJ.Spec.dj_N_moves_holds
#verify_clean FormalRV.Examples.DJ.Spec.dj_decides_constancy_of_R_depth


/-! ### §12.8 `R_depth` — THE NON-VACUITY CLAUSE DISCHARGED, AND THE RESIDUAL MADE ARITHMETIC

⚠ **`R_depth_holds` IS NOT DISCHARGED.**  It is a CONJUNCTION and only one half closes here; half a
field is not a field.  What this section does is make the other half a statement with no `Circ` in
it:

  * `dj_R_depth_sups` — the `∃ sups` clause, ∀ `env`.  §9 FINDING 2 showed `circDepth` reports `0`
    on a program `opSupports` refused; this is the guard that the depth claim is about a program
    that WAS analysed, and it is now a theorem rather than a hope.
  * `opWires_djPeval` — the scheduler's input, `djWires env`, written out at abstract `n`, `a` and
    `rec`: `n` single-wire `H`s, the `X`/`H` on the target, `p` oracle `CNOT`s sharing that target,
    `n` more `H`s, and TWO operations per record cell.  `4n + 2 + p` in all, matching §6's count.
  * `dj_R_depth_of_depth_eq` — the reduction: the field follows from the depth EQUATION alone.
  * `circDepth_djPeval` — and that equation is `(schedAll ⟨fun _ => 0, 0⟩ (djWires env)).depth = …`,
    i.e. pure `Nat` arithmetic over an explicit list.

★ **What is left, precisely.**  The ASAP fold over `djWires` at abstract width.  The intended
argument (checked against §10's twelve `#guard`s): the first `H` band puts every input wire at `1`;
`X`/`H` put the target at `2`; the `p` oracle `CNOT`s all share the target so they serialise to
`2 + p`, leaving set-bit wire `k` at `3 + popCountBelow k a`; the second `H` band adds one, peaking
at `3 + p`; each record cell adds TWO to its own wire, giving `5 + p` — and `4` when `p = 0`,
because with no `CNOT` the target never gates an input wire and one layer disappears.

⚠ The two places that need real work are the ones the sketch glosses: the oracle band's invariant is
indexed by `popCountBelow k a`, and the peak after the second band is a MAXIMUM over set bits, which
needs the LAST set bit to exist when `p > 0`.
-/

/-! #### §12.8.1 What `Circ.pevalAt` leaves: the call inlined, the three loops SYMBOLIC -/

/-- The partially-evaluated Deutsch–Jozsa program, written out.  ⚠ `rfl`: `pevalAt` stops as soon
    as the term is call-free, so this is ONE `peval1` pass, and the oracle's compile-time `ite`
    survives because `dj_rknown` is EMPTY (§6). -/
theorem djPeval_eq :
    Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg
      = (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.X (.var "n") ⨾ Circ.H (.var "n")
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.ite (GPred.testBit (.var "a") (.var "i"))
                (Circ.CX (.var "i") (.var "n")) Circ.skip)
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))) := rfl

/-! #### §12.8.2 `opSupports` over a symbolic loop -/

/-- The left-nested concatenation an `opSupports` loop fold builds. -/
def concatMap {α : Type} (g : Nat → List α) : Nat → List α
  | 0 => []
  | k + 1 => concatMap g k ++ g k

theorem concatMap_succ {α : Type} (g : Nat → List α) (k : Nat) :
    concatMap g (k + 1) = concatMap g k ++ g k := rfl

/-- **The loop rule for the supports walk**, at an ABSTRACT trip count. -/
theorem opSupports_forRange {v : String} {lo hi : GExpr} {b : Circ} {env : VarEnv}
    {aenv : ArrEnv} {off : Nat} {ctrls deps : List Nat}
    {cell : Nat → List (Bool × List Nat)}
    (h : ∀ k, opSupports ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps b = some (cell k)) :
    opSupports env aenv off ctrls deps (.forRange v lo hi b)
      = some (concatMap cell (hi.eval env aenv - lo.eval env aenv)) := by
  show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl _ (some []) = _
  generalize hi.eval env aenv - lo.eval env aenv = n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, concatMap_succ]
      show (match some (concatMap cell k),
              opSupports ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps b with
            | some x, some y => some (x ++ y) | _, _ => none) = _
      rw [h k]

/-! #### §12.8.3 The supports walk of the whole partially-evaluated program -/

/-- **THE OPERATION LIST**, at abstract `n`, `a` and `rec`.  `4n + 2 + p` entries: two `H` bands of
    `n`, the `X`/`H` on the target, `p` oracle `CNOT`s, and TWO operations per record cell.

    ⚠⚠ **THE COUNT SAID `5n + 2 + p` AND THAT WAS FALSE — CORRECTED 2026-08-17.**  It was left over
    from the `Circ.mzRecord` readout cell, which contributed THREE operations per trip; `Circ.mzInto`
    contributes two.  No `#guard` ever looked at this number (the R-line `#guard`s check `Circ.cost`
    and `circDepth`, never `(djWires env).length`), so the stale figure survived the migration.
    Re-measured: `(djWires (envAt n a (n+1))).length` is `7, 11, 17, 22, 22` at
    `(n,a) = (1,1), (2,1), (3,7), (4,15), (5,0)` — i.e. `4n + 2 + p` at every point, never `5n`. -/
def djSups (env : VarEnv) : List (Bool × List Nat) :=
  concatMap (fun k => [(false, [k])]) (djN env)
  ++ ([(false, [djN env])]
  ++ ([(false, [djN env])]
  ++ (concatMap (fun k => if (djA env).testBit k then [(false, [k, djN env])] else []) (djN env)
  ++ (concatMap (fun k => [(false, [k])]) (djN env)
  -- ★ the readout band: TWO ops per trip, each touching the qubit and its record slot.
  --   Was three (collapse / CX-copy / reset) while the record had to be reached by a `CX`.
  ++ concatMap (fun k => [(false, [k, djRecBase env + k]), (false, [k, djRecBase env + k])])
       (djN env)))))

theorem concatMap_congr {α : Type} {f g : Nat → List α} (h : ∀ k, f k = g k) :
    ∀ n, concatMap f n = concatMap g n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [concatMap_succ, concatMap_succ, ih, h k]

/-- The seq rule for the supports walk — the EQUATIONAL form. -/
theorem opSupports_seq {a b : Circ} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    {ctrls deps : List Nat} {x y : List (Bool × List Nat)}
    (ha : opSupports env aenv off ctrls deps a = some x)
    (hb : opSupports env aenv off ctrls deps b = some y) :
    opSupports env aenv off ctrls deps (a ⨾ b) = some (x ++ y) := by
  show (match opSupports env aenv off ctrls deps a, opSupports env aenv off ctrls deps b with
        | some u, some v => some (u ++ v) | _, _ => none) = _
  rw [ha, hb]

theorem opSupports_hBand (e : VarEnv) :
    opSupports e [] 0 [] [] (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))
      = some (concatMap (fun k => [(false, [k])]) (djN e)) := by
  rw [opSupports_forRange (cell := fun k => [(false, [0 + (0 + k)])]) (fun k => rfl)]
  show some (concatMap (fun k => [(false, [0 + (0 + k)])]) (djN e)) = _
  rw [concatMap_congr (g := fun k => [(false, [k])]) (fun k => by simp only [Nat.zero_add])]

theorem opSupports_oracle (env : VarEnv) :
    opSupports env [] 0 [] []
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.ite (GPred.testBit (.var "a") (.var "i")) (Circ.CX (.var "i") (.var "n"))
            Circ.skip))
      = some (concatMap
          (fun k => if (djA env).testBit k then [(false, [k, djN env])] else []) (djN env)) := by
  rw [opSupports_forRange
    (cell := fun k => if (djA env).testBit (0 + k)
                      then [(false, [0 + (0 + k), 0 + djN env])] else []) (fun k => by
    rw [apply_ite (f := fun l : List (Bool × List Nat) => (some l : Option _))]
    rfl)]
  show some (concatMap (fun k => if (djA env).testBit (0 + k)
                                 then [(false, [0 + (0 + k), 0 + djN env])] else []) (djN env)) = _
  rw [concatMap_congr (g := fun k => if (djA env).testBit k then [(false, [k, djN env])] else [])
    (fun k => by simp only [Nat.zero_add])]

theorem opSupports_recBand (env : VarEnv) :
    opSupports env [] 0 [] []
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))
      -- ★★ TWO OPS PER TRIP, NOT THREE, and both touch `{k, rec+n+k}`.  It was
      --   `[k,k]`, `[k, rec+k, k]`, `[k,k]`
      -- — a collapse of `k`, a `CX` copying `k` onto `rec+k`, and a reset of `k`.  The middle op is
      -- gone with the copy, and the first now touches the slot because the MEASUREMENT writes it.
      -- ⚠ The SLOT is `rec + n + k` since 2026-08-17 (`djRecBase`), not `rec + k`.
      -- Re-measured at `n = 2, rec = 5`: `[(false,[0,7]),(false,[0,7]),(false,[1,8]),(false,[1,8])]`.
      --
      -- ⚠ `Layering.opSupports` STILL ADDS `off` TO THE RECORD INDEX while `Circ.toBaseCom` no
      -- longer does.  Invisible here (DJ lowers at `off = 0`) and everywhere in the suite (measured:
      -- no measurement sits under an `embed`), but it is a real divergence between the depth walk
      -- and the semantics, and it should be closed when a placed measurement first appears.
      = some (concatMap
          (fun k => [(false, [k, djRecBase env + k]), (false, [k, djRecBase env + k])])
          (djN env)) := by
  rw [opSupports_forRange
    (cell := fun k => [(false, [0 + (0 + k), 0 + (djRecBase env + (0 + k))]),
                       (false, [0 + (0 + k), 0 + (djRecBase env + (0 + k))])]) (fun k => rfl)]
  show some (concatMap (fun k => [(false, [0 + (0 + k), 0 + (djRecBase env + (0 + k))]),
                       (false, [0 + (0 + k), 0 + (djRecBase env + (0 + k))])]) (djN env)) = _
  rw [concatMap_congr
    (g := fun k => [(false, [k, djRecBase env + k]), (false, [k, djRecBase env + k])])
    (fun k => by simp only [Nat.zero_add])]

theorem djPeval_opSupports (env : VarEnv) :
    opSupports env [] 0 [] [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
      = some (djSups env) := by
  have hX : opSupports env [] 0 [] [] (Circ.X (.var "n")) = some [(false, [djN env])] := by
    show (some [(false, (0 + djN env) :: ([] ++ []))] : Option (List (Bool × List Nat))) = _
    simp
  have hH : opSupports env [] 0 [] [] (Circ.H (.var "n")) = some [(false, [djN env])] := by
    show (some [(false, (0 + djN env) :: [])] : Option (List (Bool × List Nat))) = _
    simp
  rw [djPeval_eq]
  exact opSupports_seq (opSupports_hBand env)
    (opSupports_seq hX
      (opSupports_seq hH
        (opSupports_seq (opSupports_oracle env)
          (opSupports_seq (opSupports_hBand env) (opSupports_recBand env)))))

/-- ★ **DISCHARGED — the FIRST conjunct of `dj_R_depth`.**  The depth model is not looking at a
    program it failed to analyse (§9 FINDING 2). -/
theorem dj_R_depth_sups (env : VarEnv) :
    ∃ sups, opSupports env [] 0 [] []
      (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg) = some sups :=
  ⟨_, djPeval_opSupports env⟩

/-! #### §12.8.4 The SCHEDULER'S INPUT, written out -/

theorem concatMap_map {α β : Type} (f : Nat → List α) (g : α → β) :
    ∀ n, (concatMap f n).map g = concatMap (fun k => (f k).map g) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [concatMap_succ, List.map_append, ih, concatMap_succ]

/-- **THE `4n + 2 + p` OPERATION SUPPORTS, IN PROGRAM ORDER** — exactly what `circDepth` folds the
    ASAP rule over.  ∀ `n`, ∀ secret `a`, ∀ record base. -/
def djWires (env : VarEnv) : List (List Nat) :=
  concatMap (fun k => [[k]]) (djN env)
  ++ ([[djN env]]
  ++ ([[djN env]]
  ++ (concatMap (fun k => if (djA env).testBit k then [[k, djN env]] else []) (djN env)
  ++ (concatMap (fun k => [[k]]) (djN env)
  -- ★ two ops per trip, each on {qubit, its record slot} — see `djSups`.
  ++ concatMap (fun k => [[k, djRecBase env + k], [k, djRecBase env + k]]) (djN env)))))

theorem opWires_djPeval (env : VarEnv) :
    FormalRV.QParam.ExH.opWires env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
      = djWires env := by
  show ((opSupports env [] 0 [] [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)).getD
      []).map Prod.snd = _
  rw [djPeval_opSupports env]
  show (djSups env).map Prod.snd = _
  rw [djSups, djWires]
  simp only [List.map_append, concatMap_map]
  rw [concatMap_congr
    (f := fun k => List.map Prod.snd
            (if (djA env).testBit k then [((false : Bool), [k, djN env])] else []))
    (g := fun k => if (djA env).testBit k then [[k, djN env]] else [])
    (fun k => by
      show List.map Prod.snd (if (djA env).testBit k then [((false : Bool), [k, djN env])] else [])
        = if (djA env).testBit k then [[k, djN env]] else []
      rw [apply_ite (f := fun l : List (Bool × List Nat) => l.map Prod.snd)]
      rfl)
    (djN env)]
  rfl

/-! #### §12.8.5 ⚠ THE REMAINING HYPOTHESIS IS THE DEPTH EQUATION AND NOTHING ELSE -/

/-- ★★★ **`dj_R_depth` REDUCES TO ITS SECOND CONJUNCT.**  The `∃ sups` non-vacuity clause is
    discharged above, so a lane closing this field owes ONLY the ASAP-schedule equation.

    ⚠ Not a discharge of the field: `dj_R_depth` is a CONJUNCTION and half of it is not it.  What
    this buys is that the remaining work is one arithmetic statement about `djWires`, with the
    guard already in hand. -/
theorem dj_R_depth_of_depth_eq
    (h : ∀ env : VarEnv, 0 < djN env → djN env < djRec env →
      circDepth env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
        = (if popCountBelow (djN env) (djA env) = 0 then 4
           else popCountBelow (djN env) (djA env) + 5)) :
    dj_R_depth :=
  fun env h1 h4 => ⟨dj_R_depth_sups env, h env h1 h4⟩

/-- …and the equation it owes, stated over the EXPLICIT operation list.  `circDepth` is exactly the
    ASAP fold over `djWires`, so the residual is `Nat` arithmetic with no `Circ` in it. -/
theorem circDepth_djPeval (env : VarEnv) :
    circDepth env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
      = (FormalRV.QParam.ExH.schedAll ⟨fun _ => 0, 0⟩ (djWires env)).depth := by
  rw [circDepth, opWires_djPeval env]

#verify_clean FormalRV.Examples.DJ.Spec.djPeval_eq
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_forRange
#verify_clean FormalRV.Examples.DJ.Spec.concatMap_congr
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_seq
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_hBand
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_oracle
#verify_clean FormalRV.Examples.DJ.Spec.opSupports_recBand
#verify_clean FormalRV.Examples.DJ.Spec.djPeval_opSupports
#verify_clean FormalRV.Examples.DJ.Spec.dj_R_depth_sups
#verify_clean FormalRV.Examples.DJ.Spec.concatMap_map
#verify_clean FormalRV.Examples.DJ.Spec.opWires_djPeval
#verify_clean FormalRV.Examples.DJ.Spec.dj_R_depth_of_depth_eq
#verify_clean FormalRV.Examples.DJ.Spec.circDepth_djPeval



/-- The bundle, taking the depth EQUATION rather than the whole `R_depth` field — the form a lane
    closing §12.8 will actually produce. -/
def djObligations_of_depth_eq
    (h : ∀ env : VarEnv, 0 < djN env → djN env < djRec env →
      circDepth env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
        = (if popCountBelow (djN env) (djA env) = 0 then 4
           else popCountBelow (djN env) (djA env) + 5)) : DJObligations :=
  djObligations_of_R_depth (dj_R_depth_of_depth_eq h)

#verify_clean FormalRV.Examples.DJ.Spec.dj_R_depth_sups


/-! ### §12.9 THE ASAP SCHEDULER — the three load-bearing band lemmas

⚠ **`R_depth_holds` IS STILL OPEN.**  What follows are the pieces of its depth equation, verified;
the composition over the six bands of `djWires` is NOT done.

★ **A correction to §12.8's own estimate, recorded because it was wrong in the direction this
project keeps getting wrong.**  §12.8 called two steps "not routine" — the `popCountBelow`-indexed
oracle invariant, and the maximum over set bits — and budgeted 400–500 lines.  Both are below, and
`popCountBelow_last` (the argmax) went through on the first attempt in twelve lines.  The three
lemmas together are ~180 lines.  The estimate was made without attempting the work, which is the
same failure mode as the `H^{⊗n}` estimate §11 item 3 retracts.

  * `sched_singleWireBand` — a band of `n` operations on pairwise-DISJOINT wires: every wire
    advances by one and the depth is the running max.  This is `B1` and `B5`.
  * `popCountBelow_{succ,mono,lt_of_testBit,last}` — the bit-counting facts.  `popCountBelow_last`
    is the one that pins the PEAK of the schedule: a nonzero population below `n` has a LAST set
    bit, and the count strictly below it is `p − 1`.
  * `sched_oracleBand` — `B4`.  Every oracle `CNOT` touches the shared target, so they SERIALISE:
    the `j`-th runs at `ready c + j`, and set-bit wire `k` is left at `ready c + popCountBelow k a + 1`.
    ⚠ Its `hdom` hypothesis (the target is never earlier than any input wire) is what collapses the
    `max`; in DJ it holds because the target has had `X` and `H` while the inputs have had one `H`.

★ **What is left:** the record band `B6` (two operations per wire, each on the PAIR `{k, rec + k}`
— `Circ.mzInto`'s measurement writes the record slot itself, so the cell no longer contains a `CX`
copy), and the composition of the six bands through `schedAll_append`, evaluating the running max
at each stage.  ~150–200 lines on this evidence.
-/

open FormalRV.QParam.ExH (Sched stepAll schedAll)

theorem schedAll_append (st : Sched) (l1 l2 : List (List Nat)) :
    schedAll st (l1 ++ l2) = schedAll (schedAll st l1) l2 := List.foldl_append

/-- Running max of `f` over `[0,n)`, seeded at `d`. -/
def maxUpTo (f : Nat → Nat) : Nat → Nat → Nat
  | 0,     d => d
  | k + 1, d => max (maxUpTo f k d) (f k)

/-- **PROBE — a band of `n` single-wire operations on pairwise-DISJOINT wires.**
    Every wire advances by one; the depth is the running max.  This is `B1` and `B5` of `djWires`. -/
theorem sched_singleWireBand (st : Sched) : ∀ n : Nat,
    schedAll st (concatMap (fun k => [[k]]) n)
      = ⟨fun q => if q < n then 1 + st.ready q else st.ready q,
         maxUpTo (fun k => 1 + st.ready k) n st.depth⟩ := by
  intro n
  induction n with
  | zero =>
      show st = _
      cases st
      simp [maxUpTo]
  | succ k ih =>
      rw [concatMap_succ]
      show (concatMap (fun k => [[k]]) k ++ [[k]]).foldl stepAll st = _
      rw [List.foldl_append]
      show stepAll (schedAll st (concatMap (fun k => [[k]]) k)) [k] = _
      rw [ih]
      show (⟨fun q => if ([k] : List Nat).contains q then
                        1 + ([k] : List Nat).foldl
                          (fun a r => max a (if r < k then 1 + st.ready r else st.ready r)) 0
                      else (if q < k then 1 + st.ready q else st.ready q),
             max (maxUpTo (fun j => 1 + st.ready j) k st.depth)
               (1 + ([k] : List Nat).foldl
                 (fun a r => max a (if r < k then 1 + st.ready r else st.ready r)) 0)⟩ : Sched) = _
      have hfold : ([k] : List Nat).foldl
          (fun a r => max a (if r < k then 1 + st.ready r else st.ready r)) 0 = st.ready k := by
        show max 0 (if k < k then 1 + st.ready k else st.ready k) = _
        rw [if_neg (Nat.lt_irrefl k), Nat.zero_max]
      rw [hfold]
      have hready : (fun q => if ([k] : List Nat).contains q then 1 + st.ready k
                              else (if q < k then 1 + st.ready q else st.ready q))
          = fun q => if q < k + 1 then 1 + st.ready q else st.ready q := by
        funext q
        by_cases hq : q = k
        · subst hq
          rw [if_pos (by simp), if_pos (by omega)]
        · rw [if_neg (by simp; omega)]
          by_cases hlt : q < k
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      rw [hready]
      rfl

/-! ### PROBE 2 — the part I claimed is hard: the MAXIMUM is at the LAST set bit -/

theorem popCountBelow_succ (n a : Nat) :
    popCountBelow (n + 1) a = popCountBelow n a + (if a.testBit n then 1 else 0) := by
  show ((List.range (n + 1)).filter (fun i => a.testBit i)).length = _
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : a.testBit n <;> simp [h, popCountBelow]

theorem popCountBelow_mono (a : Nat) : ∀ m n, m ≤ n → popCountBelow m a ≤ popCountBelow n a := by
  intro m n
  induction n with
  | zero => intro h; rw [Nat.le_zero.mp h]
  | succ k ih =>
      intro h
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · exact le_trans (ih (by omega)) (by rw [popCountBelow_succ]; omega)
      · rw [show m = k + 1 from by omega]

/-- Every set bit below `n` has strictly fewer set bits below IT than `n` has. -/
theorem popCountBelow_lt_of_testBit (a n k : Nat) (hk : k < n) (hb : a.testBit k) :
    popCountBelow k a + 1 ≤ popCountBelow n a := by
  have h1 : popCountBelow (k + 1) a = popCountBelow k a + 1 := by
    rw [popCountBelow_succ, if_pos hb]
  rw [← h1]
  exact popCountBelow_mono a (k + 1) n (by omega)

/-- ★ **THE ARGMAX EXISTS.**  A nonzero population below `n` has a LAST set bit, and the count
    strictly below it is `p − 1` — which is what pins the peak of the ASAP schedule. -/
theorem popCountBelow_last (a : Nat) : ∀ n, 0 < popCountBelow n a →
    ∃ j, j < n ∧ a.testBit j = true ∧ popCountBelow j a + 1 = popCountBelow n a := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [popCountBelow])
  | succ k ih =>
      intro h
      by_cases hb : a.testBit k
      · exact ⟨k, by omega, hb, by rw [popCountBelow_succ, if_pos hb]⟩
      · rw [popCountBelow_succ, if_neg hb, Nat.add_zero] at h ⊢
        obtain ⟨j, hj, hjb, hjc⟩ := ih h
        exact ⟨j, by omega, hjb, hjc⟩

/-! ### PROBE 3 — the ORACLE band: `p` operations all sharing the target, so they SERIALISE -/

/-- **The oracle band.**  Every `CNOT` touches the shared target `c`, so the `j`-th one runs at
    `ready c + j` and set-bit wire `k` is left at `ready c + popCountBelow k a + 1`.

    ⚠ `hdom` (the target is never earlier than any input wire) is what makes the `max` collapse; it
    holds in DJ because the target has had `X` and `H` while the inputs have had one `H`. -/
theorem sched_oracleBand (st : Sched) (a c : Nat)
    (hdom : ∀ k, st.ready k ≤ st.ready c) : ∀ m : Nat, m ≤ c →
    schedAll st (concatMap
        (fun k => if a.testBit k then [[k, c]] else []) m)
      = ⟨fun q => if q = c then st.ready c + popCountBelow m a
                  else if q < m then
                    (if a.testBit q then st.ready c + popCountBelow q a + 1 else st.ready q)
                  else st.ready q,
         if popCountBelow m a = 0 then st.depth
         else max st.depth (st.ready c + popCountBelow m a)⟩ := by
  intro m
  induction m with
  | zero =>
      intro _
      show st = _
      cases st
      simp only [popCountBelow, List.range_zero, List.filter_nil, List.length_nil, Nat.add_zero,
        Sched.mk.injEq]
      constructor
      · funext q; by_cases h : q = c <;> simp [h]
      · simp
  | succ k ih =>
      intro hk
      rw [concatMap_succ]
      rw [schedAll_append, ih (by omega)]
      by_cases hb : a.testBit k
      · -- a CNOT fires: it runs one tick after the target, and drags wire `k` up with it
        rw [if_pos hb]
        show stepAll _ [k, c] = _
        have hkc : k ≠ c := by omega
        have hfold : ([k, c] : List Nat).foldl (fun x r => max x
              (if r = c then st.ready c + popCountBelow k a
               else if r < k then
                 (if a.testBit r then st.ready c + popCountBelow r a + 1 else st.ready r)
               else st.ready r)) 0
            = st.ready c + popCountBelow k a := by
          show max (max 0 (if k = c then _ else if k < k then _ else st.ready k))
                (if c = c then st.ready c + popCountBelow k a else _) = _
          rw [if_pos rfl, if_neg hkc, if_neg (Nat.lt_irrefl k), Nat.zero_max]
          exact Nat.max_eq_right (le_trans (hdom k) (Nat.le_add_right _ _))
        show (⟨fun q => if ([k, c] : List Nat).contains q
                then 1 + ([k, c] : List Nat).foldl (fun x r => max x
                  (if r = c then st.ready c + popCountBelow k a
                   else if r < k then
                     (if a.testBit r then st.ready c + popCountBelow r a + 1 else st.ready r)
                   else st.ready r)) 0
                else (if q = c then st.ready c + popCountBelow k a
                      else if q < k then
                        (if a.testBit q then st.ready c + popCountBelow q a + 1 else st.ready q)
                      else st.ready q),
               max (if popCountBelow k a = 0 then st.depth
                    else max st.depth (st.ready c + popCountBelow k a))
                 (1 + ([k, c] : List Nat).foldl (fun x r => max x
                   (if r = c then st.ready c + popCountBelow k a
                    else if r < k then
                      (if a.testBit r then st.ready c + popCountBelow r a + 1 else st.ready r)
                    else st.ready r)) 0)⟩ : Sched) = _
        rw [hfold, popCountBelow_succ, if_pos hb]
        have hready : (fun q => if ([k, c] : List Nat).contains q
                        then 1 + (st.ready c + popCountBelow k a)
                        else (if q = c then st.ready c + popCountBelow k a
                              else if q < k then
                                (if a.testBit q then st.ready c + popCountBelow q a + 1
                                 else st.ready q)
                              else st.ready q))
            = fun q => if q = c then st.ready c + (popCountBelow k a + 1)
                       else if q < k + 1 then
                         (if a.testBit q then st.ready c + popCountBelow q a + 1 else st.ready q)
                       else st.ready q := by
          funext q
          by_cases hqc : q = c
          · subst hqc; simp; omega
          · by_cases hqk : q = k
            · subst hqk; simp [hqc, hb]; omega
            · by_cases hlt : q < k
              · simp [hqc, hqk, hlt, show q < k + 1 by omega]
              · simp [hqc, hqk, hlt, show ¬ q < k + 1 by omega]
        rw [hready]
        have hne : ¬ (popCountBelow k a + 1 = 0) := by omega
        rw [if_neg hne]
        congr 1
        by_cases hp : popCountBelow k a = 0
        · rw [if_pos hp]; omega
        · rw [if_neg hp]; omega
      · -- no CNOT: the band contributes nothing at this index
        rw [if_neg hb]
        show schedAll _ [] = _
        rw [popCountBelow_succ, if_neg hb, Nat.add_zero]
        show (⟨_, _⟩ : Sched) = _
        congr 1
        funext q
        by_cases hqc : q = c
        · simp [hqc]
        · by_cases hlt : q < k
          · simp [hqc, hlt, show q < k + 1 by omega]
          · by_cases hqk : q = k
            · simp [hqk, hb]
            · simp [hqc, hlt, show ¬ q < k + 1 by omega]

#verify_clean FormalRV.Examples.DJ.Spec.sched_oracleBand
#verify_clean FormalRV.Examples.DJ.Spec.sched_singleWireBand
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_succ
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_mono
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_lt_of_testBit
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_last



/-! ### §12.10 ★★★★★★★ `R_depth_holds` — THE LAST FIELD.  **DJ IS 9 OF 9.**

`dj_depth_eq` closes the ASAP-schedule equation at abstract `n`, abstract secret `a` and abstract
record base, by composing the six bands of `djWires` through `schedAll_append`:

  first `H` band → every input wire at `1` (disjoint, one layer) ·
  `X`/`H` on the target → `2` ·
  the oracle → its `p` `CNOT`s ALL share the target, so they serialise to `2 + p`, leaving set-bit
    wire `k` at `3 + popCountBelow k a` ·
  second `H` band → peak `3 + p` ·
  the readout band → TWO operations per wire, both on `{k, rec + k}` → `5 + p`, and `4` when
    `p = 0`.

★ The peak is pinned by `popCountBelow_last` (§12.9): the maximum is attained at the LAST set bit,
where the count strictly below is `p − 1`.  `maxUpTo_eq_max` turns "upper bound + attained" into an
equality, which is what lets a `max` over a data-dependent family be evaluated at all.

⇒ `djObligations_proved` needs NO hypothesis, `djSpecProved` is an inhabited `GadgetSpec`, and
`dj_decides_constancy_final` says unconditionally: at every `W`-admitted parameter point the
Deutsch–Jozsa program lowers, does at least one operation, and its record band reads all-zero **iff
`f_a` is constant** — with one oracle query, ∀ `dim`, ∀ `n`, ∀ `a`, ∀ `rec`.
-/

/-! ### `maxUpTo`, evaluated -/

theorem maxUpTo_le (f : Nat → Nat) (d B : Nat) : ∀ n, d ≤ B → (∀ k, k < n → f k ≤ B) →
    maxUpTo f n d ≤ B := by
  intro n
  induction n with
  | zero => intro hd _; exact hd
  | succ k ih => intro hd h; exact max_le (ih hd (fun j hj => h j (by omega))) (h k (by omega))

theorem d_le_maxUpTo (f : Nat → Nat) (d : Nat) : ∀ n, d ≤ maxUpTo f n d := by
  intro n
  induction n with
  | zero => exact le_refl d
  | succ k ih => exact le_trans ih (le_max_left _ _)

theorem le_maxUpTo (f : Nat → Nat) (d : Nat) : ∀ n j, j < n → f j ≤ maxUpTo f n d := by
  intro n
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j k with hlt | hge
      · exact le_trans (ih j hlt) (le_max_left _ _)
      · rw [show j = k from by omega]; exact le_max_right _ _

/-- ★ `maxUpTo` is `max d B` once `B` is an upper bound that is ATTAINED. -/
theorem maxUpTo_eq_max (f : Nat → Nat) (d B n : Nat)
    (hub : ∀ k, k < n → f k ≤ B) (hj : ∃ j, j < n ∧ f j = B) :
    maxUpTo f n d = max d B := by
  obtain ⟨j, hjn, hfj⟩ := hj
  refine Nat.le_antisymm
    (maxUpTo_le f d (max d B) n (le_max_left _ _)
      (fun k hk => le_trans (hub k hk) (le_max_right _ _)))
    (max_le (d_le_maxUpTo f d n) (hfj ▸ le_maxUpTo f d n j hjn))

/-! ### `B6` — the readout band: TWO operations per wire, each on `{k, rec + k}` -/

theorem sched_ext (x y : Sched) (h1 : x.ready = y.ready) (h2 : x.depth = y.depth) : x = y := by
  cases x; cases y; simp_all

/-- One operation on a support whose LATEST wire is `w`. -/
theorem schedAll_single (S : Sched) (s : List Nat) : schedAll S [s] = stepAll S s := rfl

theorem stepAll_eval (S : Sched) (s : List Nat) (w : Nat)
    (hw : s.foldl (fun x r => max x (S.ready r)) 0 = w) :
    stepAll S s = ⟨fun q => if s.contains q then 1 + w else S.ready q, max S.depth (1 + w)⟩ := by
  rw [← hw]; rfl

/-- **`B6` — the readout band, as `Circ.mzInto` now lowers it.**  TWO operations per trip, each on
    the SAME support `{k, rec + k}`: the measurement (which writes the record slot itself) and the
    `cif`-guarded reset.  There is no longer a `CX` copy between them, so the cell is two layers
    deep, not three, and the record slot ends level with the qubit rather than one tick behind it.

    ⚠ The hypothesis is now `st.ready (rec + q) ≤ st.ready q` — NOT `… + 1`.  With both operations
    touching both wires the record slot is read on the FIRST operation, so its readiness has to be
    dominated outright for the `max` to collapse; the old cell only read it on the second. -/
theorem sched_recordBand (st : Sched) (rec : Nat) : ∀ m : Nat, m ≤ rec →
    (∀ q, q < m → st.ready (rec + q) ≤ st.ready q) →
    schedAll st (concatMap (fun k => [[k, rec + k], [k, rec + k]]) m)
      = ⟨fun q => if q < m then st.ready q + 2
                  else if rec ≤ q ∧ q - rec < m then st.ready (q - rec) + 2
                  else st.ready q,
         maxUpTo (fun k => st.ready k + 2) m st.depth⟩ := by
  intro m
  induction m with
  | zero =>
      intro _ _
      show st = _
      refine sched_ext _ _ ?_ rfl
      funext q
      simp
  | succ k ih =>
      intro hk hrec
      rw [concatMap_succ, schedAll_append, ih (by omega) (fun q hq => hrec q (by omega))]
      have hkey := hrec k (by omega)
      show schedAll (⟨_, _⟩ : Sched) [[k, rec + k], [k, rec + k]] = _
      -- ── step 0: the IH state, read at the two wires this cell touches ──
      set B : Sched :=
        ⟨fun q => if q < k then st.ready q + 2
                  else if rec ≤ q ∧ q - rec < k then st.ready (q - rec) + 2 else st.ready q,
         maxUpTo (fun j => st.ready j + 2) k st.depth⟩ with hBdef
      have hB : B.ready k = st.ready k := by
        rw [hBdef]
        show (if k < k then st.ready k + 2
              else if rec ≤ k ∧ k - rec < k then st.ready (k - rec) + 2 else st.ready k) = _
        rw [if_neg (Nat.lt_irrefl k), if_neg (by omega)]
      have hBR : B.ready (rec + k) = st.ready (rec + k) := by
        rw [hBdef]
        show (if rec + k < k then st.ready (rec + k) + 2
              else if rec ≤ rec + k ∧ rec + k - rec < k then st.ready (rec + k - rec) + 2
              else st.ready (rec + k)) = _
        rw [if_neg (by omega), if_neg (by omega)]
      -- ── the two operations of the cell, innermost first ──
      show stepAll (stepAll B [k, rec + k]) [k, rec + k] = _
      rw [stepAll_eval B [k, rec + k] (st.ready k)
        (by show max (max 0 (B.ready k)) (B.ready (rec + k)) = _; rw [hB, hBR]; omega)]
      set C : Sched :=
        ⟨fun q => if ([k, rec + k] : List Nat).contains q then 1 + st.ready k else B.ready q,
         max B.depth (1 + st.ready k)⟩ with hCdef
      have hC : C.ready k = 1 + st.ready k := by
        rw [hCdef]; show (if ([k, rec + k] : List Nat).contains k then _ else _) = _
        rw [if_pos (by simp)]
      have hCR : C.ready (rec + k) = 1 + st.ready k := by
        rw [hCdef]; show (if ([k, rec + k] : List Nat).contains (rec + k) then _ else _) = _
        rw [if_pos (by simp)]
      rw [stepAll_eval C [k, rec + k] (1 + st.ready k)
        (by
          show max (max 0 (C.ready k)) (C.ready (rec + k)) = _
          rw [hC, hCR]; omega)]
      -- ── assemble ──
      refine sched_ext _ _ ?_ ?_
      · funext q
        show (if ([k, rec + k] : List Nat).contains q then 1 + (1 + st.ready k) else C.ready q)
            = (if q < k + 1 then st.ready q + 2
               else if rec ≤ q ∧ q - rec < k + 1 then st.ready (q - rec) + 2 else st.ready q)
        by_cases hq : q = k
        · have hr : st.ready q = st.ready k := by rw [hq]
          rw [if_pos (by simp [hq]), if_pos (show q < k + 1 by omega)]
          omega
        · by_cases hqr : q = rec + k
          · have hr : st.ready (q - rec) = st.ready k := by
              congr 1; omega
            rw [if_pos (by simp [hqr]), if_neg (show ¬ q < k + 1 by omega),
              if_pos (show rec ≤ q ∧ q - rec < k + 1 from ⟨by omega, by omega⟩)]
            omega
          · rw [if_neg (by simp; omega)]
            show (if ([k, rec + k] : List Nat).contains q then 1 + st.ready k else B.ready q) = _
            rw [if_neg (by simp; omega), hBdef]
            show (if q < k then st.ready q + 2
                  else if rec ≤ q ∧ q - rec < k then st.ready (q - rec) + 2 else st.ready q) = _
            by_cases hlt : q < k
            · rw [if_pos hlt, if_pos (show q < k + 1 by omega)]
            · rw [if_neg hlt, if_neg (show ¬ q < k + 1 by omega)]
              by_cases hin : rec ≤ q ∧ q - rec < k
              · rw [if_pos hin, if_pos ⟨hin.1, by omega⟩]
              · rw [if_neg hin, if_neg (by rintro ⟨h1, h2⟩; exact hin ⟨h1, by omega⟩)]
      · show max C.depth (1 + (1 + st.ready k))
            = maxUpTo (fun j => st.ready j + 2) (k + 1) st.depth
        rw [hCdef, hBdef]
        show max (max (maxUpTo (fun j => st.ready j + 2) k st.depth) (1 + st.ready k))
              (1 + (1 + st.ready k))
            = max (maxUpTo (fun j => st.ready j + 2) k st.depth) (st.ready k + 2)
        omega

theorem maxUpTo_const (c d n : Nat) (hn : 0 < n) : maxUpTo (fun _ => c) n d = max d c :=
  maxUpTo_eq_max _ d c n (fun _ _ => le_refl c) ⟨0, hn, rfl⟩

/-! ### THE SIX-BAND COMPOSITION -/

/-- ★★★★★★ **THE DEPTH EQUATION**, at abstract `n`, abstract secret `a` and abstract record base.
    `p + 5` when the oracle fires at all, `4` when it does not — INDEPENDENT of `n`, against a gate
    count of `4n + 2 + p` (⚠ `5n + 2 + p` until 2026-08-17; see `djSups`).  That gap is the
    parallelism claim.

    ⚠ **ONE LAYER SHALLOWER THAN THE PREVIOUS VERSION OF THIS THEOREM** (`p + 6` / `5`).  Nothing
    about the schedule argument changed: the readout cell did.  `Circ.mzInto` lowers to two
    operations on `{k, rec + n + k}` where `Circ.mzRecord` lowered to three, because the measurement
    now writes the record slot itself instead of being copied there by a `CX`.  Re-measured by the
    §R `#guard`, not adjusted to fit.

    ⚠ **THE VALUE DID NOT MOVE WHEN THE BAND DID (2026-08-17).**  `sched_recordBand` takes the band
    base as a PARAMETER and the schedule depends on it only through "record wires are untouched
    when the readout starts", which `W4` gives at `rec + n` exactly as it gave at `rec`.  Both
    `#guard`s below re-measured to the same numbers; there is no delta here to report. -/
theorem dj_depth_eq (env : VarEnv) (hn : 0 < djN env) (hnr : djN env < djRec env) :
    (FormalRV.QParam.ExH.schedAll ⟨fun _ => 0, 0⟩ (djWires env)).depth
      = (if popCountBelow (djN env) (djA env) = 0 then 4
         else popCountBelow (djN env) (djA env) + 5) := by
  -- ★ the record band starts STRICTLY above the target: `rec + n > n` because `rec > n ≥ 1`.
  have hle : djN env < djRecBase env := by
    have h : djRecBase env = djRec env + djN env := rfl
    omega
  set n := djN env with hnd
  set a := djA env with had
  set rec := djRecBase env with hrd
  rw [djWires, ← hnd, ← had, ← hrd]
  rw [schedAll_append, schedAll_append, schedAll_append, schedAll_append, schedAll_append]
  -- B1: the first H band
  rw [sched_singleWireBand ⟨fun _ => 0, 0⟩ n]
  rw [show maxUpTo (fun _ : Nat => 1 + 0) n 0 = 1 from by
    rw [maxUpTo_const 1 0 n hn]; omega]
  have hS1 : (⟨fun q => if q < n then 1 + (⟨fun _ => 0, 0⟩ : Sched).ready q
                        else (⟨fun _ => 0, 0⟩ : Sched).ready q, 1⟩ : Sched)
      = ⟨fun q => if q < n then 1 else 0, 1⟩ := by
    refine sched_ext _ _ ?_ rfl
    funext q
    by_cases h : q < n <;> simp [h]
  rw [hS1]
  -- B2 and B3: the X and the H on the target
  have hS3 : schedAll (schedAll (⟨fun q => if q < n then 1 else 0, 1⟩ : Sched) [[n]]) [[n]]
      = ⟨fun q => if q = n then 2 else if q < n then 1 else 0, 2⟩ := by
    refine sched_ext _ _ ?_ ?_
    · funext q
      by_cases hq : q = n <;> simp [schedAll, stepAll, hq]
    · simp [schedAll, stepAll, Nat.lt_irrefl]
  rw [hS3]
  -- B4: the oracle.  ⚠ from here on the states are normalised POINTWISE, never restated whole
  set r3 : Nat → Nat := fun q => if q = n then 2 else if q < n then 1 else 0 with hr3
  have h3n : r3 n = 2 := by rw [hr3]; simp
  have h3k : ∀ k, k < n → r3 k = 1 := by
    intro k hk; rw [hr3]; simp only []; rw [if_neg (by omega), if_pos hk]
  rw [sched_oracleBand ⟨r3, 2⟩ a n
    (fun k => by
      show r3 k ≤ r3 n
      rw [h3n, hr3]
      simp only []
      split
      · omega
      · split <;> omega) n (le_refl n)]
  -- B5: the second H band
  rw [sched_singleWireBand _ n]
  -- B6: the readout band
  -- ⚠ the record band now reads `rec + q` on its FIRST operation, so the hypothesis is the
  -- outright domination `ready (rec + q) ≤ ready q`, not `≤ ready q + 1`.  It holds because no
  -- band before `B6` has ever touched a record wire: `ready (rec + q)` is still `0`.
  rw [sched_recordBand _ rec n (by omega) (fun q hq => by
    show (if rec + q < n then 1 + _ else _) ≤ _
    rw [if_neg (by omega)]
    show (if rec + q = n then (⟨r3, 2⟩ : Sched).ready n + popCountBelow n a
          else if rec + q < n then _ else (⟨r3, 2⟩ : Sched).ready (rec + q)) ≤ _
    rw [if_neg (by omega), if_neg (by omega)]
    show r3 (rec + q) ≤ _
    rw [hr3]
    simp only []
    rw [if_neg (by omega), if_neg (by omega)]
    exact Nat.zero_le _)]
  -- what is left is `Nat` arithmetic over two nested `maxUpTo`s
  have hR4 : ∀ k, k < n →
      (if k = n then 2 + popCountBelow n a
       else if k < n then (if a.testBit k then 2 + popCountBelow k a + 1 else r3 k) else r3 k)
        = (if a.testBit k then 3 + popCountBelow k a else 1) := by
    intro k hk
    rw [if_neg (by omega), if_pos hk, h3k k hk]
    by_cases hb : a.testBit k <;> simp [hb] <;> omega
  show maxUpTo (fun k => (if k < n then 1 + _ else _) + 2) n
        (maxUpTo (fun k => 1 + _) n (if popCountBelow n a = 0 then (⟨r3, 2⟩ : Sched).depth
          else max (⟨r3, 2⟩ : Sched).depth ((⟨r3, 2⟩ : Sched).ready n + popCountBelow n a))) = _
  rw [show (⟨r3, 2⟩ : Sched).ready n = 2 from h3n,
    show (⟨r3, 2⟩ : Sched).depth = 2 from rfl]
  by_cases hp : popCountBelow n a = 0
  · have hnb : ∀ k, k < n → a.testBit k = false := by
      intro k hk
      by_contra hb
      have := popCountBelow_lt_of_testBit a n k hk (by simpa using hb)
      omega
    rw [maxUpTo_eq_max _ _ 4 n
        (fun k hk => by simp only []; rw [if_pos hk, hR4 k hk, hnb k hk]; simp)
        ⟨0, hn, by simp only []; rw [if_pos hn, hR4 0 hn, hnb 0 hn]; simp⟩]
    rw [maxUpTo_eq_max _ _ 2 n
        (fun k hk => by simp only []; rw [hR4 k hk, hnb k hk]; simp)
        ⟨0, hn, by simp only []; rw [hR4 0 hn, hnb 0 hn]; simp⟩,
      if_pos hp]
    rw [if_pos hp]
    omega
  · obtain ⟨j, hjn, hjb, hjc⟩ := popCountBelow_last a n (by omega)
    rw [maxUpTo_eq_max _ _ (5 + popCountBelow n a) n
        (fun k hk => by
          simp only []
          rw [if_pos hk, hR4 k hk]
          by_cases hb : a.testBit k
          · rw [if_pos hb]
            have := popCountBelow_lt_of_testBit a n k hk hb
            omega
          · rw [if_neg hb]; omega)
        ⟨j, hjn, by simp only []; rw [if_pos hjn, hR4 j hjn, if_pos hjb]; omega⟩]
    rw [maxUpTo_eq_max _ _ (3 + popCountBelow n a) n
        (fun k hk => by
          simp only []
          rw [hR4 k hk]
          by_cases hb : a.testBit k
          · rw [if_pos hb]
            have := popCountBelow_lt_of_testBit a n k hk hb
            omega
          · rw [if_neg hb]; omega)
        ⟨j, hjn, by simp only []; rw [hR4 j hjn, if_pos hjb]; omega⟩,
      if_neg hp]
    rw [if_neg hp]
    omega

/-- ★★★★★★ **DISCHARGED — `DJObligations.R_depth_holds`, THE LAST FIELD.** -/
theorem dj_R_depth_holds : dj_R_depth :=
  dj_R_depth_of_depth_eq (fun env hn hnr => by
    rw [circDepth_djPeval env]
    exact dj_depth_eq env hn hnr)

/-- ★★★★★★★ **ALL NINE OBLIGATIONS, DISCHARGED.**  No hypothesis remains. -/
def djObligations_proved : DJObligations := djObligations_of_R_depth dj_R_depth_holds

/-- ★★★★★★★ **THE DELIVERABLE.**  `FormalRV/QParamSpec/SPECS.md` §1 as an INHABITED `GadgetSpec` —
    W/S/A/R/N, every line a field, every field a theorem. -/
noncomputable def djSpecProved : FormalRV.QParamSpec.GadgetSpec := djSpec djObligations_proved

/-- ★★★★★★★ **DEUTSCH–JOZSA IS DECIDED, UNCONDITIONALLY.**  ∀ `dim`, ∀ `n`, ∀ secret `a`,
    ∀ record base, at every `W`-admitted point: the program lowers, does at least one operation,
    and its record band reads all-zero **iff `f_a` is CONSTANT** — with ONE oracle query. -/
theorem dj_decides_constancy_final (dim : Nat) (env : VarEnv) (hw : dj_W dim env) :
    ∃ C : FormalRV.Framework.BaseCom dim,
      (FormalRV.QParam.elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C
        ∧ 0 < FormalRV.QParamSpec.comOps C
        ∧ (probAllRecordsZero dim
              (FormalRV.Framework.BaseCom.c_eval C
                (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (fun _ => false)))
              (djRecBase env) (djN env) = 1
            ↔ ∀ x, djF (djN env) (djA env) x = false) :=
  dj_decides_constancy_of_R_depth dj_R_depth_holds dim env hw

#verify_clean FormalRV.Examples.DJ.Spec.maxUpTo_eq_max
#verify_clean FormalRV.Examples.DJ.Spec.sched_recordBand
#verify_clean FormalRV.Examples.DJ.Spec.dj_depth_eq
#verify_clean FormalRV.Examples.DJ.Spec.dj_R_depth_holds
#verify_clean FormalRV.Examples.DJ.Spec.dj_decides_constancy_final
-- ⚠ THESE TWO WERE UNGATED.  `djSpecProved` is the suite's ONE inhabited `GadgetSpec` and the
-- file's headline deliverable, and nothing was checking its axioms.  An obligation that is not
-- under the verifier is not a closed obligation, however green the build looks.
#verify_clean FormalRV.Examples.DJ.Spec.djObligations_proved
#verify_clean FormalRV.Examples.DJ.Spec.djSpecProved


end FormalRV.Examples.DJ.Spec

/-! ## §11. ⚠ THE RESIDUAL LEDGER — what a reviewer must not assume is done

  1. ✅✅ **CLOSED 2026-08-15 — ALL NINE OBLIGATIONS ARE DISCHARGED.**  `lowers`, `loopsLive`,
     `loopsLiveSource`, `R_holds` (2026-08-14); `N_refuted` (§12.4), `S_holds` (§12.6), `A_holds`
     and `N_moves_holds` (§12.7), `R_depth_holds` (§12.10).  `djObligations_proved` takes NO
     hypothesis; `djSpecProved` is an INHABITED `GadgetSpec`; `dj_decides_constancy_final` is
     unconditional.

     ⚠ Two estimates in this very file were wrong, in the direction the project keeps getting
     wrong, and both are retracted in place: item 3 below (`dj_S` "needs a `2ⁿ`-term sum and an
     interference argument" — it needs neither), and §12.8's budget for the depth equation
     ("400–500 lines, two steps not routine" — the two steps named were the cheapest, and
     `popCountBelow_last` went through on the first attempt in twelve lines).  ★ The lesson both
     times: an estimate produced WITHOUT ATTEMPTING THE WORK is a guess, and a cheap probe settles
     it in minutes.

  2. ✅ **RESOLVED — the Deutsch–Jozsa promise is PROVED** (`§1`, `dj_promise`), both halves and as
     an `↔`.  It was listed here as an open obligation and as a tenth `DJObligations` field; the
     field is deleted and the proof is four lemmas (`djF_congr`, `djF_flip`, `djF_exists_set_bit`,
     `djF_balanced`).  ⚠ Kept as a ledger entry rather than removed, because the history is the
     point: this is the ONE line of `§1` that the exercise's defined oracle turns from a hypothesis
     into a theorem, and a reader who saw the earlier draft must be able to see that it moved.

  3. ⚠⚠ **RETRACTED 2026-08-15 — THIS ENTRY WAS WRONG ABOUT ITS OWN DIFFICULTY, AND IN A NAMED
     WAY.**  It read: *"`dj_S` is the hardest line and I expect it to stay hardest … `c_eval` of the
     read loop is a `2ⁿ`-term sum of projector conjugations, and the interference argument that
     makes the balanced case vanish lives in the H-conjugated basis."*

     **There is no `2ⁿ`-term sum in the proof, and no interference argument.**  `dj_S_holds`
     (§12.6) never writes a sum over basis states at all.  The reason is `§12.5`: the target wire
     is in `|−⟩`, so the oracle's `CNOT`s are phase kickback, and — this is the part the estimate
     missed — the usable form of that fact is the OPERATOR identity `cnot_minusProj`
     (`CNOT b c · P₋(c) = Z b · P₋(c)`), not a statement about a state.  With it the argument never
     leaves the operator level: the oracle collapses to a `Z`-product, the two `H` bands meet it as
     `H·Z^{aᵢ}·H = X^{aᵢ}` per wire, and both halves of that sandwich were ALREADY IN THE TREE
     (`H_Z_H_eq_X`, `H_H_eq_one`).  The genuinely new object is one lemma of about forty lines.

     ★ The general lesson, and it is the same one the `HANDOFF_2026-08-14b` correction records:
     the estimate classified by the SHAPE OF THE PROGRAM (a measured band ⇒ a sum over outcomes)
     instead of by whether the circuit ENTANGLES.  It does not.  ⚠ What the entry got right: `dj_S`
     IS true, and `§10`'s numerical endpoints were consistent with it.

  4. **`FormalRV/QParamSpec/Norm.lean:154`'s `loopsLive` is vacuous** (`§9`, compiled).  Repaired here by
     an EXTRA obligation, not by editing another lane's file.

  5. **`Layering.supportsOf`'s `.getD []` makes `circDepth` report `0` on an un-inlined program**
     (`§9`, compiled).  Guarded here by `dj_R_depth`'s `∃ sups` clause; the underlying `.getD` is
     in the frozen tree and is not this lane's to change.  ⚠ Note the `∃ sups` clause is a BELT: the
     depth equation itself already excludes `0` (it asserts `4` or `p+5`).  It is kept as the
     separating obligation, not because the equation needs it.

  6. **`R`'s `meas = n` may not be read as "the program measures `n` times"** (`§6`).  The lowering
     contains `2n` `Com.meas` nodes, because `costSymN` prices `.cif` at its body while `toBaseCom`
     lowers it to a measurement.  The `R` equation as stated is true; the physical reading is not.
     Frozen tree, so recorded rather than repaired.

  7. **`loopsLiveSource` is blind to the oracle's own loop** (`§8`), because `loopsRun` has no
     `.call` arm.  `W1` is what actually excludes that zero-trip point.

  8. ✅ **RESOLVED 2026-08-15 — the bundle is INHABITED.**  `dj_W` is satisfiable
     (`dj_W_is_satisfiable`, §7), `djObligations_proved` (§12.10) builds the record from nothing,
     and the four §8 payoff theorems are therefore statements about the CIRCUIT with no hypothesis
     left anywhere.  ★ `#verify_clean` ACCEPTs all of them, and their axiom sets are
     `[propext, Quot.sound, Classical.choice]` — no `sorryAx`, no `decide`, no `native_decide`.

     ⚠ What a reviewer should still check independently: §10's `#guard`s are INSTANTIATION and are
     not part of any proof; the norm says they are sanity checks and never the claim.  Every claim
     above is ∀-parametric in `dim`, `n`, the secret `a` and the record base.
-/