/-
  FormalRV.Shor.ProgramAdapters.VanillaManifest
  ─────────────────────────────────────────────
  ★ The vanilla order-finding claim, as a MANIFEST whose non-vacuity is structural.

  `Shor/Specification/Algorithm.lean` makes `RunSpec` carry its own admissibility and
  achievability witnesses as FIELDS.  This module builds the vanilla manifest, and the point of
  the exercise is what that forces:

    * `admissible` must exhibit a configuration satisfying the precondition;
    * `achievable`  must exhibit a value satisfying the postcondition there.

  Both are discharged at `witness15` — `N = 15`, an ODD composite.  Under the pre-repair strict
  hypotheses that is IMPOSSIBLE: `VanillaRelaxed.strict_hyps_exclude_odd` proves the strict
  precondition is contradictory at every odd `N`.  So this manifest could not have been built
  around the degenerate capstone.

  **That is the anti-cheat working.**  The degeneracy shipped in the default build, kernel-clean,
  behind 41 `#print axioms` lines, a CODEOWNERS-owned boundary and a build-failing AST digest —
  and not one of them noticed, because all of them are satisfied by a vacuous theorem.  A
  required witness field is not.  If this structure had existed, the bug could not have compiled.

  ## What pins the program

  `astDigest` here is a coarse structural fingerprint (`nodeCount`), useful as a stable
  identifier for the `claims.yaml` row.  **It is not the pin.**  The load-bearing pin is the
  term-level `#guard shorProgram = …` in `Shor/Program/AuditManifest.lean`, restated in §1 as a
  theorem so the manifest and its pin cannot drift apart.  A number is a weaker statement than a
  term equality and this module does not pretend otherwise.
-/
import FormalRV.Shor.ProgramAdapters.VanillaFactoring
import FormalRV.Shor.Specification.Algorithm

namespace FormalRV.Shor.ProgramAdapters

open FormalRV.SQIRPort FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Denote
open FormalRV.Shor.ProgramAdapters.DenoteU
open FormalRV.Shor.Specification

/-! ## §1. The structural fingerprint, and the real pin -/

/-- Node count of a parameter expression. -/
def gexprNodes : GExpr → Nat
  | .var _ | .lit _ | .idx _ _ => 1
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b =>
      1 + gexprNodes a + gexprNodes b

/-- Node count of a predicate. -/
def gpredNodes : GPred → Nat
  | .testBit a b => 1 + gexprNodes a + gexprNodes b
  | .isZero e | .nonzero e => 1 + gexprNodes e

/-- **Structural fingerprint of a program.**  Coarse by construction -- see the header: the pin
is `AuditManifest`'s term `#guard`, not this number. -/
def circNodes : Circ → Nat
  | .skip => 1
  | .X q => 1 + gexprNodes q
  | .CX a b => 1 + gexprNodes a + gexprNodes b
  | .CCX a b c => 1 + gexprNodes a + gexprNodes b + gexprNodes c
  | .H q => 1 + gexprNodes q
  | .Rz q k => 1 + gexprNodes q + gexprNodes k
  | .measure q c => 1 + gexprNodes q + gexprNodes c
  | .cif c b => 1 + gexprNodes c + circNodes b
  | .prim _ args => 1 + (args.map gexprNodes).sum
  | .call _ args _ => 1 + (args.map gexprNodes).sum
  | .ctrl q b => 1 + gexprNodes q + circNodes b
  | .embed o b => 1 + gexprNodes o + circNodes b
  | .ite p a b => 1 + gpredNodes p + circNodes a + circNodes b
  | .seq a b => 1 + circNodes a + circNodes b
  | .forRange _ lo hi b => 1 + gexprNodes lo + gexprNodes hi + circNodes b
  | .forRangeH _ lo hi b => 1 + gexprNodes lo + gexprNodes hi + circNodes b
  | .forRangeDown _ hi b => 1 + gexprNodes hi + circNodes b
  | .inv b => 1 + circNodes b

-- The fingerprint of the frozen program.  Build-failing: a structural edit moves it.
#guard circNodes FormalRV.Shor.Program.shorProgram = 41

/-- **THE REAL PIN, restated here.**  `AuditManifest.lean` `#guard`s the frozen program against
this exact term; carrying it as a theorem in the manifest module means the manifest cannot be
built around a program the pin does not cover. -/
theorem shorProgram_pinned :
    FormalRV.Shor.Program.shorProgram
      = (Circ.prim "npar_H" [GExpr.var "m"]
          ⨾ Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m")
              (Circ.ctrl (GExpr.var "j")
                (Circ.embed (GExpr.var "m")
                  (Circ.call "modMulMCP"
                    [ GExpr.var "bits", GExpr.var "N"
                    , GExpr.mod (GExpr.pow (GExpr.var "a")
                        (GExpr.pow (GExpr.lit 2) FormalRV.Shor.Program.revIdx)) (GExpr.var "N")
                    , GExpr.mod (GExpr.pow (GExpr.var "ainv")
                        (GExpr.pow (GExpr.lit 2) FormalRV.Shor.Program.revIdx))
                        (GExpr.var "N") ] MapExpr.idM)))
          ⨾ Circ.prim "QFTinv" [GExpr.var "m"]
          ⨾ Circ.prim "measure_phase" [GExpr.var "m"]) := rfl

/-! ## §2. The specification

Stated over `ShorCfg`, at the RELAXED regime — the one the repo's own headline uses and the one
that admits odd moduli. -/

/-- The vanilla precondition: the standard Shor sizing regime, the multiplier's own sizing
conditions, and a modular inverse. -/
def VanillaPre (cfg : ShorCfg) : Prop :=
  BasicSettingRelaxed cfg.a cfg.r cfg.N cfg.m cfg.bits ∧
    VerifiedCircuitSizing cfg.N cfg.bits ∧
    cfg.a * cfg.ainv % cfg.N = 1

/-- The vanilla postcondition: the success probability clears the Shor floor. -/
def VanillaPost (cfg : ShorCfg) (p : ℝ) : Prop := p ≥ κ / (Nat.log2 cfg.N : ℝ) ^ 4

/-- **★ The vanilla `RunSpec` — and its two required witnesses.**

`admissible` and `achievable` are both discharged at `witness15`, i.e. at `N = 15`.  Neither is
constructible under the pre-repair strict hypotheses: `strict_hyps_exclude_odd` proves those are
contradictory at every odd modulus.  The specification structure therefore rejects the
degenerate regime by construction, rather than by review. -/
def vanillaSpec : RunSpec ShorCfg where
  Pre := VanillaPre
  Post := VanillaPost
  admissible := ⟨witness15, witness15_basic, witness15_sizing, witness15_inv⟩
  achievable := by
    obtain ⟨p, _, hp⟩ := shorProgram_succeeds_at_15
    exact ⟨witness15, ⟨witness15_basic, witness15_sizing, witness15_inv⟩, p, hp⟩

/-! ## §3. The manifest, and the claim it makes -/

/-- **The frozen vanilla order-finding manifest.**  `programId` matches the `claims.yaml` row. -/
def vanillaManifest : AlgorithmManifest ShorCfg where
  programId := "order_finding_vanilla_v1"
  version := 2
  astDigest := circNodes FormalRV.Shor.Program.shorProgram
  syntaxVersion := "GateLang-18ctor-2026-07-25"
  semanticsVersion := "DenoteU-compositional-2026-07-25"
  specificationId := "vanilla_order_finding_relaxed_v1"
  operationSignature := "prim npar_H ; forRange ctrl embed call modMulMCP ; prim QFTinv ; prim measure_phase"
  spec := vanillaSpec

/-- **★ THE MANIFEST HOLDS.**  The frozen program's compositional denotation meets the declared
specification at every admissible configuration.

This is the single statement a `claims.yaml` row should point at: it names the program, the
specification and the denotation together, and — because `RunSpec` carries its witnesses — it
cannot be satisfied vacuously. -/
theorem vanillaManifest_holds :
    ManifestHolds vanillaManifest
      (fun cfg => denoteProbU cfg FormalRV.Shor.Program.shorProgram) := by
  intro cfg hpre
  obtain ⟨hbasic, hsizing, hinv⟩ := hpre
  obtain ⟨p, hp, hbound⟩ := shorProgram_succeedsU_relaxed cfg hbasic hsizing hinv
  exact ⟨p, hp, hbound⟩

/-- Non-vacuity, delivered by the structure rather than argued: the manifest's claim produces an
actual value at an actual configuration. -/
theorem vanillaManifest_witness :
    ∃ cfg p, denoteProbU cfg FormalRV.Shor.Program.shorProgram = some p
             ∧ vanillaManifest.spec.Post cfg p := by
  have h := ManifestHolds.witness vanillaManifest_holds
  obtain ⟨cfg, p, hp, hpost⟩ := h
  exact ⟨cfg, p, hp, hpost⟩

/-- **The degenerate regime is not admissible.**  Recorded next to the manifest: the strict
hypotheses the pre-repair capstone used cannot supply `vanillaSpec.admissible` at `N = 15`, so a
manifest built around them would have failed to elaborate. -/
theorem degenerate_regime_excluded (a r m bits : Nat)
    (h_basic : BasicSetting a r 15 m bits) (hN2b : 2 * 15 ≤ 2 ^ bits) : False :=
  strict_capstone_cannot_reach_15 a r m bits h_basic hN2b

end FormalRV.Shor.ProgramAdapters

#verify_clean FormalRV.Shor.ProgramAdapters.shorProgram_pinned
#verify_clean FormalRV.Shor.ProgramAdapters.vanillaManifest_holds
#verify_clean FormalRV.Shor.ProgramAdapters.vanillaManifest_witness
#verify_clean FormalRV.Shor.ProgramAdapters.degenerate_regime_excluded
