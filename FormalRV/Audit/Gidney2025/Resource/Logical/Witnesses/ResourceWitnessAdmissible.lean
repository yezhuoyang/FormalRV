import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessConjuncts

/-!
# Admissible context for the parsed Gidney 2025 top specification

This module gives a concrete admissible context for the parsed `spec gidney2025`. It re-reads the spec from
the file and welds it to the one the column is priced against (§1), counts the conjuncts of the parsed
`requires` and shows they name the prime arrays (`gidney2025_requires_conjunct_count`,
`gidney2025_requires_names_the_prime_arrays`, §2), and builds the witness context `gAdmCtx` with constructed
tables (`WitnessTablesAt`) at which the parsed `requires` holds
(`gidney2025_admissible_point_satisfies_its_parsed_requires`, §3). It proves the resource column at the same
point (`gidney2025_column_is_satisfiable_at_the_admissible_point`, §4) and the control that the cost-only
context does not meet the semantic precondition (`gidney2025_parsed_requires_is_false_at_the_cost_context`,
§5). The parsed check is authoritative; there is no hand-transcribed arithmetic mirror.

## The witness

The point and the fuel (`F + 400`) are in `WitnessPoint`: `cl = 18` (the `requires` asks `W3a*w3 ≤ cl`),
disjoint table regions (`offL3c = 1024`, `offL4 = 7168`), and the 40-bit fixture with all six of its primes
as instance data of the context. The conjuncts other than the two table laws are proved in
`ResourceWitnessConjuncts` (`adm_of_tables`); the last conjunct, that the primes are a residue system, holds
because the six fixture primes are distinct (`adm_crtUnits`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000

namespace FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.Audit.Gidney2025.WitnessPoint
open FormalRV.Audit.Gidney2025.WitnessTablesAt (tanfW tbarW leaf57_holds leaf58_holds)
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic (gpAtN gpAt_app_value powMod_app_value
  prime_table_facts prime_unit_power)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables EntryCtx entryBound entryLaw
  entryBound_iff entryLaw_iff)
open FormalRV.Shor.Witness (winProd)

/-! ## §1 THE SPEC, RE-READ FROM THE FILE, WELDED TO THE ONE THE COLUMN IS PRICED AGAINST

`WitnessPoint` re-parses `Gidney2025.prog` (`gAdmDefs`, `gAdmTopReq`) and welds the fresh parse to
`ResourceProof`'s constants by `rfl` (`WitnessPoint.gAdmTopReq_is_gTopReq`,
`WitnessPoint.gAdmDefs_is_gDefs`), so a stale olean fails there. -/

/-! ## §2 HOW MANY CONJUNCTS THERE ARE, AND WHAT IS NOT AMONG THEM

THE COUNT IS A GUARD, NOT DECORATION.  The number also appears in `ResourceProof.lean` §33f's
docstring and in the prober's verdict line, and in both places it is PROSE.  Here it is the parse
-- which is why THIS line, and only this line, went red when the `.prog` gained four clauses
(55 on 2026-09-20; 59 after the 2026-09-30 table-law and requires-propagation edits; 60 after the
2026-10-01 generalization appended `1 ≤ Mtrunc(modN, shT)`; 64 after the 2026-10-10 repair of
finding S2 appended `trunc = Mtrunc(modN, shT)`, the two conditions on `resProd(P)` and the
relation of the two bases; 65 after the 2026-10-11 decision on finding S12 appended the
residue-system clause `∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1`). -/

/-- leaves of the `∧` spine of a parsed proposition. -/
def andLeaves : SProp' → Nat
  | .and l r => andLeaves l + andLeaves r
  | _        => 1

/-- The actual number of conjuncts is a source-change regression pin. -/
theorem gidney2025_requires_conjunct_count : andLeaves gAdmTopReq.requires = 65 := rfl

mutual
/-- does a name occur as a variable / array / `define` head anywhere in an expression? -/
def sMentions (s : String) : SExpr → Bool
  | .var t          => t == s
  | .lit _          => false
  | .neg a          => sMentions s a
  | .add a b        => sMentions s a || sMentions s b
  | .sub a b        => sMentions s a || sMentions s b
  | .mul a b        => sMentions s a || sMentions s b
  | .div a b        => sMentions s a || sMentions s b
  | .fdiv a b       => sMentions s a || sMentions s b
  | .mod a b        => sMentions s a || sMentions s b
  | .pow a b        => sMentions s a || sMentions s b
  | .shr a b        => sMentions s a || sMentions s b
  | .max a b        => sMentions s a || sMentions s b
  | .min a b        => sMentions s a || sMentions s b
  | .xor a b        => sMentions s a || sMentions s b
  | .sum _ bd bo    => sMentions s bd || sMentions s bo
  | .prod _ bd bo   => sMentions s bd || sMentions s bo
  | .sqrt a         => sMentions s a
  | .log2 a         => sMentions s a
  | .exp a          => sMentions s a
  | .sin a          => sMentions s a
  | .cos a          => sMentions s a
  | .pi             => false
  | .isqrt a        => sMentions s a
  | .ilog2 a        => sMentions s a
  | .floorE a       => sMentions s a
  | .omega k n      => sMentions s k || sMentions s n
  | .iota           => false
  | .idx nm i       => nm == s || sMentions s i
  | .amp nm i       => nm == s || sMentions s i
  | .app f as       => f == s || sMentionsL s as
  | .appFun f as x  => f == s || sMentionsL s as || sMentions s x
  | .bandRead _ lo hi st => sMentions s lo || sMentions s hi || sMentions s st
  | .iteCmp _ l r a b    =>
      sMentions s l || sMentions s r || sMentions s a || sMentions s b

/-- the list arm — spelled out rather than `as.any`, for the reason `SExpr.subst`'s own docstring
    gives: inside a lambda the termination checker cannot see that the elements come from `as`. -/
def sMentionsL (s : String) : List SExpr → Bool
  | []      => false
  | a :: as => sMentions s a || sMentionsL s as
end

/-- …and in a proposition. -/
def pMentions (s : String) : SProp' → Bool
  | .tt | .ff       => false
  | .cmp _ l r      => sMentions s l || sMentions s r
  | .not p          => pMentions s p
  | .and l r        => pMentions s l || pMentions s r
  | .or l r         => pMentions s l || pMentions s r
  | .imp l r        => pMentions s l || pMentions s r
  | .iff l r        => pMentions s l || pMentions s r
  | .allLt _ bd bo  => sMentions s bd || pMentions s bo
  | .exLt _ bd bo   => sMentions s bd || pMentions s bo
  | .allAmp _ bo    => pMentions s bo

/-- The repaired top row names both circuit arrays and their defining prime values. -/
theorem gidney2025_requires_names_the_prime_arrays :
    pMentions "Pmod" gAdmTopReq.requires = true
      ∧ pMentions "Pm1" gAdmTopReq.requires = true
      ∧ pMentions "pAt" gAdmTopReq.requires = true := ⟨rfl, rfl, rfl⟩

/-- …and the CONTROL that says the detector has teeth.  Without this the theorem above is
    satisfied just as well by a `pMentions` that returns `false` for everything. -/
theorem gidney2025_mentions_detector_has_teeth :
    pMentions "cl" gAdmTopReq.requires = true
      ∧ pMentions "cb" gAdmTopReq.requires = true
      ∧ pMentions "Mtrunc" gAdmTopReq.requires = true
      ∧ pMentions "ehLogD" gAdmTopReq.requires = true
      ∧ pMentions "notAName" gAdmTopReq.requires = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## §3 THE WITNESS, WITH ITS TABLES

`WitnessTablesAt.tanfW` holds, block by block, the algebraic-normal-form coefficients of the
functions the table laws name, and `tbarW` its bit transposition, so the two table conjuncts hold
for every index at once (`leaf57_holds`, `leaf58_holds`); nothing is enumerated. -/

/-- THE ADMISSIBLE CONTEXT: the witness point with its constructed tables. -/
noncomputable def gAdmCtx : Ctx := admCtx tanfW tbarW

/-- **EVERY CONJUNCT OF THE ACTUAL PARSED `requires` HOLDS AT THE WITNESS**, at every fuel
above 400 (the table laws' `lookupVal` needs `anfFuel 4 17 16 + 2 = 311`). -/
theorem gidney2025_admissible_point_satisfies_its_parsed_requires (F : Nat) :
    SProp'.holds gAdmDefs (F + 400) gAdmCtx gAdmTopReq.requires :=
  adm_of_tables tanfW tbarW F (leaf57_holds F) (leaf58_holds F)

/-! ## §4 THE RESOURCE COLUMN AT THE SAME POINT -/

/-- the witness environment the column is elaborated in -/
def gAdmEnv : VarEnv :=
  [ ("m", 4), ("maskBits", 1), ("P", 6)
  , ("W1", 2), ("w1", 2), ("D", 21), ("cl", 18)
  , ("w3", 2), ("W3a", 9), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 9), ("f", 24)
  , ("trunc", 730295), ("primeStride", 8192)
  , ("offL1", 0), ("offL3a", 1024), ("offL3b", 2048), ("offL3c", 1024), ("offL4", 7168)
  , ("mx", 3), ("my", 1), ("gradBits", 4)
  , ("gradBase", 16), ("expBase", 12), ("dlogBase", 16), ("accBase", 85), ("resBase", 163)
  , ("helpBase", 217), ("addrBase", 271), ("ppBase", 279), ("top", 295)
  , ("recBase", 103581), ("recTop", 103929), ("ehLogD", 3) ]

/-- the witness arrays: the constructed tables and the prime channel -/
noncomputable def gAdmArr : ArrEnv :=
  [ ("Tanf", tanfW), ("Tbar", tbarW), ("Pmod", pAtN), ("Pm1", fun k => pAtN k - 1)
  , ("Gpr", gpAtN), ("DLW", dwW) ]

/-- the parsed resource column is priced at the admissible point, tables included -/
theorem gidney2025_column_is_satisfiable_at_the_admissible_point :
    SpecCost gAdmEnv gAdmArr (elabAt gGadgets gAdmArr (1 + 64) gAdmEnv gProgC) gTopReq gDefs 64
      (gCtxTop 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295 8192 0 1024 2048 1024 7168 3 1 2
        tanfW tbarW) :=
  gidney2025_R_count_parsed_holds 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295
    8192 0 1024 2048 1024 7168 3 1 2
    tanfW tbarW gAdmEnv gAdmEnv 1 gAdmArr
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **THE ADMISSIBILITY POINT IS THE COLUMN'S POINT.**  `gAdmCtx`'s variables are the column
context's, verbatim, with the thirteen layout names and the four instance parameters appended,
and its arrays are the column context's arrays with the two instance arrays appended. -/
theorem gAdmCtx_extends_the_column_context :
    gAdmCtx.vars =
      (gCtxTop 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295 8192 0 1024 2048 1024 7168 3 1 2
        tanfW tbarW).vars ++ admLayout ++ admParams
    ∧ gAdmCtx.arrs =
      (gCtxTop 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295 8192 0 1024 2048 1024 7168 3 1 2
        tanfW tbarW).arrs ++ admArrs := ⟨rfl, rfl⟩

/-- the admissible context carries the witness instance tables `admTables`
(`Pmod = pAtN`, `Gpr = gpAtN`, `DLW = dwW`). -/
theorem gAdmCtx_tables : admTables.At gAdmCtx := adm_tables tanfW tbarW

/-- THE THREE HYPOTHESES `gidney2025_R_count_parsed_holds` NEEDS AND THIS BLOCK DOES NOT STATE,
    HOLDING AT THE WITNESS: `pAt(i) − 1 < 2^cl` over the prime table, and the `Pmod`/`Pm1` array
    channel the elaborated program reads. -/
theorem gidney2025_three_absent_callee_preconditions_hold_at_the_witness :
    65171 ≤ 2 ^ 18
      ∧ (∀ k, k < 6 → (GExpr.idx "Pm1" (GExpr.lit k)).eval gAdmEnv gAdmArr = pAtN k - 1)
      ∧ (∀ k, k < 6 → (GExpr.idx "Pmod" (GExpr.lit k)).eval gAdmEnv gAdmArr = pAtN k) :=
  ⟨by norm_num, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## §5 THE CONTROL: THE COST-ONLY CONTEXT DOES NOT MEET THE SEMANTIC PRECONDITION -/

/-- the toy context `ResourceProof.gidney2025_column_is_satisfiable` is stated against -/
noncomputable def gCostCtx : Ctx :=
  gCtxTop 35065 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)

/-- the cost context does not bind `ehLogD`, and `Ctx.lookupVar` answers `0` -/
theorem gCost_ehLogD : gCostCtx.lookupVar "ehLogD" = (0 : ℂ) := rfl

/-- The cost-only context omits the positive short-logarithm parameter (and its `cl = 17` has
`W3a*w3 = 18 > cl`), so it does not satisfy the parsed semantic precondition. -/
theorem gidney2025_parsed_requires_is_false_at_the_cost_context :
    ¬ SProp'.holds gAdmDefs 64 gCostCtx gAdmTopReq.requires := by
  intro h
  have hd : SProp'.holds gAdmDefs 64 gCostCtx
      (.cmp .lt (.lit 0) (.var "ehLogD")) := by
    unfold gAdmTopReq at h
    simp only [SProp'.holds] at h ⊢
    tauto
  norm_num [SProp'.holds, CmpOp.rel, SExpr.evalF, toI, gCost_ehLogD] at hd

#print axioms gAdmTopReq_is_gTopReq
#print axioms gAdmDefs_is_gDefs
#print axioms gidney2025_requires_conjunct_count
#print axioms gidney2025_requires_names_the_prime_arrays
#print axioms gidney2025_mentions_detector_has_teeth
#print axioms gidney2025_admissible_point_satisfies_its_parsed_requires
#print axioms gAdmCtx_tables
#print axioms gidney2025_column_is_satisfiable_at_the_admissible_point
#print axioms gAdmCtx_extends_the_column_context
#print axioms gidney2025_three_absent_callee_preconditions_hold_at_the_witness
#print axioms gidney2025_parsed_requires_is_false_at_the_cost_context

end FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible
