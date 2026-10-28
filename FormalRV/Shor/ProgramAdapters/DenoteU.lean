import FormalRV.Shor.ProgramAdapters.Denote

/-!
# Compositional, stage-by-stage denotation of the frozen Shor program

This module narrows the interpretation of `Denote` to a three-entry name dictionary and proves the
composition: `denoteU` denotes each node of the program's `seq` spine into an existing object
(`npar_H` to `BaseUCom.npar_H`, the loop to `BaseUCom.npar`, `ctrl` to `BaseUCom.control`, `embed`
to `map_qubits`, the `modMulMCP` call to `Gate.toUCom` of `Circ.toGate [] (Equiv.cModMulMCP …)`,
`QFTinv` to the gate-decomposed `BaseUCom.QFTinv`, and `measure_phase` to the Born-rule sum
`bornPhaseSum`). `shorProgram_skeleton_eq_QPE_var_lsb` and `denoteU_shorPrefix` prove by `rfl` that
the stages, in the order the program writes them, compose to `SQIRPort.QPE_var_lsb`, with the LSB
re-indexing read from the program's own argument expressions. Hence
`denoteProbU cfg shorProgram = some (probability_of_success …)` (`denoteProbU_shorProgram`, agreeing
with `Denote.denoteShorProgram`), and `shorProgram_succeedsU` states the success bound about the
frozen program. The dictionary entries, the input state supplied by `bornPhaseSum`, the gadget name
and the order `r` remain interpretations; mangled programs denote nothing and changed arguments
denote a different number.

## Proved here, assumed as a unit in `Denote`

- `Denote`'s A1, the composition: `npar_H m`, the controlled powers and `QFTinv m` compose to
  `QPE_var_lsb m anc F`, including the order of the stages, the controlled-powers loop being `npar`
  over exactly `m` iterations with `control i` at iteration `i`, and the oracle at offset `m` (the
  `embed` node), all checked against the program text.
- `Denote`'s A2, the LSB re-indexing: the oracle at iteration `i` comes from evaluating the program's
  own argument expressions with the loop binder bound to `i`, and the resulting
  `a ^ (2 ^ (m-1-i)) % N` is definitionally `astModMulFamily … (revIndex m i)`.

## Still interpretation

A name-to-definition dictionary is what a denotational semantics is, plus one state:

- D1. `"npar_H"`, `"QFTinv"` and `"measure_phase"` mean `BaseUCom.npar_H`, `BaseUCom.QFTinv` and
  `bornPhaseSum`. These names are uninterpreted in `Circ` (`Circ.toGate` sends `prim` to `Gate.I`).
- D2. The input state `|0⟩_m ⊗ |1⟩_bits ⊗ |0⟩_anc` (`Shor_initial_state`) is supplied by
  `bornPhaseSum`; the program has no state-preparation node.
- D3. (`Denote`'s A3) the gadget name `"modMulMCP"` means `Equiv.cModMulMCP`, anchored by
  `decide`-checked examples in `Equiv.lean` at small `bits`; parametrically it is an interpretation.
- D4. (`Denote`'s A4) the order `r` comes from the configuration, not from syntax.

`control`'s `app3 ↦ SKIP` clause is vacuous here: `BaseUnitary` has only `R` (one qubit) and `CNOT`,
so `UCom.app3` is never populated in a `BaseUCom`, and `Gate.toUCom` emits a Toffoli as the
Clifford+T sequence `BaseUCom.CCX`. `control` therefore descends into every gate of the oracle, and
`ctrl` is routed to it and nothing else. Proved downstream and transported unchanged: the arithmetic
(`Equiv.modMulMCP_toGate`: the gadget's `Circ.toGate` is the verified `modmult_MCP_gate`), the Shor
analysis (`SQIRPort.Shor_correct_var`) and the success bound `astShorProgram_correct_wt`.
-/

namespace FormalRV.Shor.ProgramAdapters.DenoteU


-- These modules previously LIVED in `FormalRV.Shor.Program`, so the frozen layer's names
-- (`shorProgram`, `shorGadgets`, `revIdx`, …) resolved by namespace.  They are adapters and
-- now live in `ProgramAdapters`; the frozen names must therefore be opened explicitly.
open FormalRV.Shor.Program
open FormalRV.SQIRPort
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Denote
open FormalRV.Shor.ProgramAdapters.SpecTransplant
open GExpr Circ

/-! ## 1. Splitting the measurement stage off the unitary prefix.

The unitary part of a program is everything before the trailing `measure_phase` stage.  The split
is STRUCTURAL (it walks the program's own `seq` spine), computable, and `#guard`ed below. -/

/-- Strip a trailing `prim "measure_phase" [var mv]` stage off the right end of a program's `seq`
    spine, returning the remaining (unitary) prefix and the name of the measured width parameter.
    `none` if the program does not end in a `measure_phase` stage. -/
def splitMeasure : Circ → Option (Circ × String)
  | .seq a b =>
      match splitMeasure b with
      | some (b', mv) => some (.seq a b', mv)
      | none =>
          match b with
          | .prim "measure_phase" [.var mv] => some (a, mv)
          | _ => none
  | _ => none

/-- The frozen program's unitary prefix: the three QPE stages, in the order the program lists
    them. (Not a new spec — it is `shorProgram` with its last stage removed, see
    `splitMeasure_shorProgram`.) -/
def shorPrefix : Circ :=
  prim "npar_H" [var "m"]
    ⨾ forRange "j" (lit 0) (var "m")
        (ctrl (var "j")
          (Circ.embed (var "m")
            (call "modMulMCP"
              [ var "bits", var "N"
              , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
              , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
    ⨾ prim "QFTinv" [var "m"]

/-- The split of the FROZEN program is exactly `shorPrefix` plus a `measure_phase` on `m`. -/
theorem splitMeasure_shorProgram : splitMeasure shorProgram = some (shorPrefix, "m") := rfl

/-! ## 2. The compositional UNITARY denotation. -/

/-- Total register width the denotation runs at: precision register `m`, data register `bits`,
    SQIR-faithful ancillas `3·bits+11`. -/
abbrev dimOf (env : List (String × Nat)) (mv : String) (bitsE : GExpr) : Nat :=
  (GExpr.var mv).eval env
    + (bitsE.eval env + FormalRV.Arithmetic.sqir_modmult_rev_anc (bitsE.eval env))

/-- **THE UNITARY DENOTATION.** Denotes a program's `seq` spine stage by stage into the repo's own
    `BaseUCom` builders; any node it does not recognise denotes `none`.

    `mv` / `jv` / `bitsE` are the precision-variable name, the loop-binder name and the data-width
    expression, all READ OFF the program text by `Denote.matchShorProgram` before this function is
    called (they fix the register widths, which are type indices here, so they cannot be discovered
    during the traversal); every node the traversal meets is checked against them.

    The oracle at loop iteration `i` is the program's own argument expressions
    `aArg`, `ainvArg` EVALUATED in the environment extended with `(jv, i)` — i.e. the multipliers
    really are read out of the loop body and instantiated at the loop index. -/
noncomputable def denoteU (env : List (String × Nat)) (mv jv : String) (bitsE : GExpr) :
    Circ → Option (FormalRV.Framework.BaseUCom (dimOf env mv bitsE))
  | .prim "npar_H" [.var mv'] =>
      if mv' = mv then
        some (FormalRV.Framework.BaseUCom.npar_H ((GExpr.var mv).eval env))
      else none
  | .prim "QFTinv" [.var mv'] =>
      if mv' = mv then
        some (FormalRV.Framework.BaseUCom.QFTinv ((GExpr.var mv).eval env))
      else none
  | .forRange jv' (.lit 0) (.var mv')
      (.ctrl (.var jv1)
        (.embed (.var mv1)
          (.call "modMulMCP" [bE, nE, aArg, ainvArg] _))) =>
      if jv' = jv ∧ jv1 = jv ∧ mv' = mv ∧ mv1 = mv ∧ bE = bitsE then
        some (FormalRV.Framework.BaseUCom.npar ((GExpr.var mv).eval env) (fun i =>
          FormalRV.Framework.BaseUCom.control i
            (map_qubits (fun q => (GExpr.var mv).eval env + q)
              (FormalRV.Arithmetic.Gate.toUCom
                  (bitsE.eval env + FormalRV.Arithmetic.sqir_modmult_rev_anc (bitsE.eval env))
                (Circ.toGate []
                  (FormalRV.Shor.ProgramAdapters.Equiv.cModMulMCP (bE.eval env) (nE.eval env)
                    (aArg.eval ((jv, i) :: env)) (ainvArg.eval ((jv, i) :: env))))))))
      else none
  | .seq a b =>
      match denoteU env mv jv bitsE a, denoteU env mv jv bitsE b with
      | some x, some y => some (FormalRV.Framework.UCom.seq x y)
      | _, _ => none
  | _ => none

/-! ### The composition theorem — this is what stops being an assumption. -/

/-- **THE COMPOSITION IS THE REPO'S QPE.** The three dictionary entries, composed in the order the
    frozen program writes them, are *definitionally* `SQIRPort.QPE_var_lsb` at the AST oracle
    family. `rfl`: `QPE_var_lsb → QPE_var → Framework.BaseUCom.QPE → npar_H ; controlled_powers ;
    QFTinv`, `controlled_powers f n = npar n (fun i => control i (f i))`, and
    `revIndex m i = m - 1 - i` is the very expression the program's exponent evaluates to. -/
theorem shorProgram_skeleton_eq_QPE_var_lsb (cfg : ShorCfg) :
    FormalRV.Framework.UCom.seq (FormalRV.Framework.BaseUCom.npar_H cfg.m)
        (FormalRV.Framework.UCom.seq
          (FormalRV.Framework.BaseUCom.npar cfg.m (fun i =>
            FormalRV.Framework.BaseUCom.control i
              (map_qubits (fun q => cfg.m + q)
                (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits (revIndex cfg.m i)))))
          (FormalRV.Framework.BaseUCom.QFTinv cfg.m))
      = QPE_var_lsb cfg.m (cfg.bits + FormalRV.Arithmetic.sqir_modmult_rev_anc cfg.bits)
          (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits) := rfl

/-- **The frozen prefix denotes the repo's QPE circuit.** Every stage was read off the program
    text; the result is the existing `QPE_var_lsb` at the existing AST oracle family. -/
theorem denoteU_shorPrefix (cfg : ShorCfg) :
    denoteU cfg.env "m" "j" (var "bits") shorPrefix
      = some (QPE_var_lsb cfg.m (cfg.bits + FormalRV.Arithmetic.sqir_modmult_rev_anc cfg.bits)
                (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits)) := rfl

/-! ## 3. The measurement stage: the Born-rule sum. -/

/-- **The `measure_phase` dictionary entry.** Measure the `m`-qubit precision register of
    `U |0⟩_m|1⟩_bits|0⟩_anc` and score each outcome by the classical post-processor `r_found`.
    This is the body of `SQIRPort.probability_of_success` with `Shor_final_state` inlined and the
    unitary left as a parameter — see `bornPhaseSum_QPE_var_lsb`. -/
noncomputable def bornPhaseSum (a r N m bits anc : Nat)
    (U : BaseUCom (m + (bits + anc))) : ℝ :=
  ∑ x ∈ Finset.range (2 ^ m),
    r_found x m r a N *
      prob_partial_meas (basis_vector (2 ^ m) x)
        (QState.cast (b := 2 ^ m * 2 ^ bits * 2 ^ anc)
          (by rw [pow_add, pow_add, mul_assoc])
          (uc_eval U (Shor_initial_state m bits anc)))

/-- At `U = QPE_var_lsb …` the Born sum IS the repo's `probability_of_success` (`rfl`: this is the
    delta-unfolding of `Shor_final_state`). -/
theorem bornPhaseSum_QPE_var_lsb (a r N m bits anc : Nat)
    (f : Nat → BaseUCom (bits + anc)) :
    bornPhaseSum a r N m bits anc (QPE_var_lsb m (bits + anc) f)
      = probability_of_success a r N m bits anc f := rfl

/-! ## 4. The top-level denotation of a PROGRAM. -/

/-- **THE TOP-LEVEL DENOTATION.** `denoteProbU cfg p`:

    1. reads `p`'s parameters — precision variable, loop binder, data-width / modulus / multiplier
       argument expressions — with the existing `Denote.matchShorProgram` (they fix the register
       widths, which are type indices, and the classical post-processing arguments `a`, `N`);
    2. splits the trailing `measure_phase` stage off `p`'s own `seq` spine (`splitMeasure`);
    3. denotes the remaining prefix STAGE BY STAGE into the repo's `BaseUCom` builders
       (`denoteU`), and
    4. wraps it in the Born-rule sum (`bornPhaseSum`).

    Everything except the order `r` (D4) and the input state (D2) comes from the program text. -/
noncomputable def denoteProbU (cfg : ShorCfg) (p : Circ) : Option ℝ :=
  match matchShorProgram p with
  | none => none
  | some s =>
      match splitMeasure p with
      | none => none
      | some (pre, mv) =>
          if mv = s.mVar then
            match denoteU cfg.env s.mVar s.jVar s.bitsE pre with
            | none => none
            | some U =>
                some (bornPhaseSum (s.aE.eval cfg.env) cfg.r (s.NE.eval cfg.env)
                        ((GExpr.var s.mVar).eval cfg.env) (s.bitsE.eval cfg.env)
                        (FormalRV.Arithmetic.sqir_modmult_rev_anc (s.bitsE.eval cfg.env)) U)
          else none

/-- **The frozen program's denotation, with every stage's repo object explicit.** Read the RHS as
    the dictionary: `npar_H` ← `prim "npar_H"`, `npar`/`control` ← `forRange`/`ctrl`,
    `map_qubits (·+m)` ← `embed (var "m")`, `astModMulFamily … (revIndex m i)` ←
    `call "modMulMCP" [bits, N, a^(2^(m-1-j)) mod N, ainv^(2^(m-1-j)) mod N]`, `QFTinv` ←
    `prim "QFTinv"`, `bornPhaseSum` ← `prim "measure_phase"`. -/
theorem denoteProbU_shorProgram_explicit (cfg : ShorCfg) :
    denoteProbU cfg shorProgram
      = some (bornPhaseSum cfg.a cfg.r cfg.N cfg.m cfg.bits
                (FormalRV.Arithmetic.sqir_modmult_rev_anc cfg.bits)
                (FormalRV.Framework.UCom.seq (FormalRV.Framework.BaseUCom.npar_H cfg.m)
                  (FormalRV.Framework.UCom.seq
                    (FormalRV.Framework.BaseUCom.npar cfg.m (fun i =>
                      FormalRV.Framework.BaseUCom.control i
                        (map_qubits (fun q => cfg.m + q)
                          (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits (revIndex cfg.m i)))))
                    (FormalRV.Framework.BaseUCom.QFTinv cfg.m)))) := rfl

/-- **THE LINK.** The compositional denotation of the frozen program is the very quantity
    `SpecTransplant.astShorProgram_correct` bounds. `rfl`: §2's composition theorem plus §3's
    Born-sum identity. -/
theorem denoteProbU_shorProgram (cfg : ShorCfg) :
    denoteProbU cfg shorProgram
      = some (probability_of_success cfg.a cfg.r cfg.N cfg.m cfg.bits
                (FormalRV.Arithmetic.sqir_modmult_rev_anc cfg.bits)
                (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits)) := rfl

/-- The compositional denotation agrees with `Denote.denoteShorProgram` on the frozen program: this
    file REFINES the earlier one (same number, finer justification), it does not replace it. -/
theorem denoteProbU_eq_denoteShorProgram (cfg : ShorCfg) :
    denoteProbU cfg shorProgram = denoteShorProgram cfg shorProgram := rfl

/-! ## 5. THE CAPSTONE — about the frozen program. -/

/-- **CAPSTONE — vanilla Shor's success bound, stated about the FROZEN PROGRAM `shorProgram`,
    under the compositional denotation.**

    `shorProgram` denotes a probability — via the stage-by-stage reading of §2–§4, whose composition
    into the repo's QPE is PROVED (`denoteU_shorPrefix`) — and that probability is
    `≥ κ / (log₂ N)⁴`.

    Proof: `denoteProbU_shorProgram` (`rfl`) followed by the EXISTING kernel-clean
    `SpecTransplant.astShorProgram_correct_wt`. No part of the Shor analysis is re-derived. -/
theorem shorProgram_succeedsU (cfg : ShorCfg)
    (h_basic : BasicSetting cfg.a cfg.r cfg.N cfg.m cfg.bits)
    (hbits : 1 ≤ cfg.bits) (hN2 : 2 ≤ cfg.N)
    (hNb : cfg.N ≤ 2 ^ cfg.bits) (hN2b : 2 * cfg.N ≤ 2 ^ cfg.bits)
    (h_inv : cfg.a * cfg.ainv % cfg.N = 1) :
    ∃ p : ℝ, denoteProbU cfg shorProgram = some p
             ∧ p ≥ κ / (Nat.log2 cfg.N : ℝ) ^ 4 :=
  ⟨_, denoteProbU_shorProgram cfg,
    astShorProgram_correct_wt cfg.a cfg.ainv cfg.r cfg.N cfg.m cfg.bits
      h_basic hbits hN2 hNb hN2b h_inv⟩

/-- The same capstone with the oracle well-typedness side condition left to the caller (the exact
    hypothesis set of `SpecTransplant.astShorProgram_correct`). -/
theorem shorProgram_succeedsU_of_wt (cfg : ShorCfg)
    (h_basic : BasicSetting cfg.a cfg.r cfg.N cfg.m cfg.bits)
    (hbits : 1 ≤ cfg.bits) (hN2 : 2 ≤ cfg.N)
    (hNb : cfg.N ≤ 2 ^ cfg.bits) (hN2b : 2 * cfg.N ≤ 2 ^ cfg.bits)
    (h_inv : cfg.a * cfg.ainv % cfg.N = 1)
    (h_wt : ∀ i, i < cfg.m →
      uc_well_typed (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits i)) :
    ∃ p : ℝ, denoteProbU cfg shorProgram = some p
             ∧ p ≥ κ / (Nat.log2 cfg.N : ℝ) ^ 4 :=
  ⟨_, denoteProbU_shorProgram cfg,
    astShorProgram_correct cfg.a cfg.ainv cfg.r cfg.N cfg.m cfg.bits
      h_basic hbits hN2 hNb hN2b h_inv h_wt⟩

/-! ## 6. program-sensitivity guards.

`#guard` (kernel-evaluated at build time) covers the two COMPUTABLE stages of `denoteProbU`
(`matchShorProgram`, `splitMeasure`).  The unitary stage `denoteU` is `noncomputable` (it produces
`BaseUCom` terms carrying real-valued rotation angles), so `#guard` cannot evaluate it; its
sensitivity is stated as `rfl` theorems instead — equally kernel-checked, and strictly more
informative, since they exhibit the DIFFERENT term a mangled program denotes. -/

-- The frozen program splits, and splits into exactly the three-stage prefix.
#guard (splitMeasure shorProgram).isSome
#guard splitMeasure shorProgram = some (shorPrefix, "m")

-- The measurement stage really is required, and really is the LAST stage.
#guard (splitMeasure progNoMeasure).isNone
#guard (splitMeasure (prim "measure_phase" [var "m"] ⨾ prim "QFTinv" [var "m"])).isNone
#guard (splitMeasure (prim "npar_H" [var "m"])).isNone

-- The stage-1 reader still rejects every mangled program (guards inherited from `Denote.lean`).
#guard (matchShorProgram shorProgram).isSome
#guard (matchShorProgram progNoLoop).isNone
#guard (matchShorProgram progNoMeasure).isNone
#guard (matchShorProgram progMSBExponent).isNone
#guard (matchShorProgram progWrongGadget).isNone
#guard (matchShorProgram progUncontrolled).isNone
#guard (matchShorProgram progNoEmbed).isNone

/-! ### Mangled programs denote NOTHING. -/

theorem denoteProbU_progNoLoop (cfg : ShorCfg) : denoteProbU cfg progNoLoop = none := rfl
theorem denoteProbU_progNoMeasure (cfg : ShorCfg) : denoteProbU cfg progNoMeasure = none := rfl
theorem denoteProbU_progMSBExponent (cfg : ShorCfg) :
    denoteProbU cfg progMSBExponent = none := rfl
theorem denoteProbU_progWrongGadget (cfg : ShorCfg) :
    denoteProbU cfg progWrongGadget = none := rfl
theorem denoteProbU_progUncontrolled (cfg : ShorCfg) :
    denoteProbU cfg progUncontrolled = none := rfl
theorem denoteProbU_progNoEmbed (cfg : ShorCfg) : denoteProbU cfg progNoEmbed = none := rfl

/-! ### Programs that DO match denote a DIFFERENT number when their arguments differ. -/

/-- `a` and `ainv` exchanged in the program text: the oracle family swaps with them. -/
theorem denoteProbU_progSwapped (cfg : ShorCfg) :
    denoteProbU cfg progSwapped
      = some (probability_of_success cfg.ainv cfg.r cfg.N cfg.m cfg.bits
                (FormalRV.Arithmetic.sqir_modmult_rev_anc cfg.bits)
                (astModMulFamily cfg.ainv cfg.a cfg.N cfg.bits)) := rfl

/-- Data width changed from `bits` to `m` in the program text: the family, the register widths and
    the ancilla count all follow the TEXT. -/
theorem denoteProbU_progWidthM (cfg : ShorCfg) :
    denoteProbU cfg progWidthM
      = some (probability_of_success cfg.a cfg.r cfg.N cfg.m cfg.m
                (FormalRV.Arithmetic.sqir_modmult_rev_anc cfg.m)
                (astModMulFamily cfg.a cfg.ainv cfg.N cfg.m)) := rfl

/-! ### Sensitivity of the UNITARY stage itself (these are the checks only a compositional
denotation can make — `Denote.matchShorProgram` could not see any of them). -/

/-- An unknown primitive name denotes nothing — `prim` is not an escape hatch. -/
theorem denoteU_unknown_prim (cfg : ShorCfg) :
    denoteU cfg.env "m" "j" (var "bits") (prim "QFT" [var "m"]) = none := rfl

/-- A Hadamard layer on the WRONG width parameter denotes nothing. -/
theorem denoteU_wrong_width_var (cfg : ShorCfg) :
    denoteU cfg.env "m" "j" (var "bits") (prim "npar_H" [var "bits"]) = none := rfl

/-- A controlled-powers loop that does not start at `0` denotes nothing. -/
theorem denoteU_loop_lo_nonzero (cfg : ShorCfg) :
    denoteU cfg.env "m" "j" (var "bits")
        (forRange "j" (lit 1) (var "m")
          (ctrl (var "j")
            (Circ.embed (var "m")
              (call "modMulMCP"
                [ var "bits", var "N"
                , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
                , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))) = none := rfl

/-- A loop whose body is controlled by a qubit OTHER than the loop index denotes nothing. -/
theorem denoteU_wrong_control (cfg : ShorCfg) :
    denoteU cfg.env "m" "j" (var "bits")
        (forRange "j" (lit 0) (var "m")
          (ctrl (var "m")
            (Circ.embed (var "m")
              (call "modMulMCP"
                [ var "bits", var "N"
                , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
                , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))) = none := rfl

/-- A loop whose oracle is embedded at the WRONG offset denotes nothing (the data register must
    start immediately above the precision register). -/
theorem denoteU_wrong_offset (cfg : ShorCfg) :
    denoteU cfg.env "m" "j" (var "bits")
        (forRange "j" (lit 0) (var "m")
          (ctrl (var "j")
            (Circ.embed (var "bits")
              (call "modMulMCP"
                [ var "bits", var "N"
                , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
                , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))) = none := rfl

/-- **The EXPONENT is read from the text, not hard-coded.** Feed the loop the MSB-first exponent
    `2^j` instead of the frozen `2^(m-1-j)` and the denotation hands stage `i` the oracle
    `astModMulFamily … i` — NOT `… (revIndex m i)`.  So the `revIndex` in `denoteU_shorPrefix` is a
    consequence of what the frozen program writes, not of what this file assumes (that is what it
    means for assumption A2 to be discharged).  (`Denote.matchShorProgram` rejects this program at
    stage 1, so `denoteProbU` still denotes it `none` — see `denoteProbU_progMSBExponent`.) -/
theorem denoteU_msb_exponent_reads_the_text (cfg : ShorCfg) :
    denoteU cfg.env "m" "j" (var "bits")
        (forRange "j" (lit 0) (var "m")
          (ctrl (var "j")
            (Circ.embed (var "m")
              (call "modMulMCP"
                [ var "bits", var "N"
                , mod (pow (var "a")    (pow (lit 2) (var "j"))) (var "N")
                , mod (pow (var "ainv") (pow (lit 2) (var "j"))) (var "N") ] MapExpr.idM))))
      = some (FormalRV.Framework.BaseUCom.npar cfg.m (fun i =>
                FormalRV.Framework.BaseUCom.control i
                  (map_qubits (fun q => cfg.m + q)
                    (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits i)))) := rfl

/-- **Stage ORDER is read from the text.** The same three stages written in a different order
    denote a different composition — `QFTinv` first and the Hadamard layer last. (Compare
    `shorProgram_skeleton_eq_QPE_var_lsb`: that composition, and only that one, is `QPE_var_lsb`.) -/
theorem denoteU_swapped_stages (cfg : ShorCfg) :
    denoteU cfg.env "m" "j" (var "bits")
        (prim "QFTinv" [var "m"]
          ⨾ forRange "j" (lit 0) (var "m")
              (ctrl (var "j")
                (Circ.embed (var "m")
                  (call "modMulMCP"
                    [ var "bits", var "N"
                    , mod (pow (var "a")    (pow (lit 2) revIdx)) (var "N")
                    , mod (pow (var "ainv") (pow (lit 2) revIdx)) (var "N") ] MapExpr.idM)))
          ⨾ prim "npar_H" [var "m"])
      = some (FormalRV.Framework.UCom.seq (FormalRV.Framework.BaseUCom.QFTinv cfg.m)
                (FormalRV.Framework.UCom.seq
                  (FormalRV.Framework.BaseUCom.npar cfg.m (fun i =>
                    FormalRV.Framework.BaseUCom.control i
                      (map_qubits (fun q => cfg.m + q)
                        (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits (revIndex cfg.m i)))))
                  (FormalRV.Framework.BaseUCom.npar_H cfg.m))) := rfl

end FormalRV.Shor.ProgramAdapters.DenoteU

-- Axiom-cleanliness gate: the compositional denotation and its capstone add NO axioms.
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.splitMeasure_shorProgram
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.shorProgram_skeleton_eq_QPE_var_lsb
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.denoteU_shorPrefix
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.bornPhaseSum_QPE_var_lsb
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.denoteProbU_shorProgram
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.denoteProbU_shorProgram_explicit
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.shorProgram_succeedsU
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.shorProgram_succeedsU_of_wt
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.denoteProbU_progNoLoop
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.denoteProbU_progSwapped
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.denoteU_msb_exponent_reads_the_text
#verify_clean FormalRV.Shor.ProgramAdapters.DenoteU.denoteU_swapped_stages
