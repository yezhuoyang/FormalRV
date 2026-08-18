/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
  ══════════════════════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **SEMANTIC READINESS OF THE IDEAL-QFT PROGRAM, AND PAPER-CONSISTENCY OF
  EVERYTHING THAT IS NOT THE QFT.**

  PROOFS ONLY.  The program is `FormalRV/Shor/Program/GE2021IdealQFT.lean`.

  ## §1 — "everything except the QFT is the paper's", as ONE theorem

  `nonQFT_gadgets_resolve_identically` : for EVERY gadget name other than the four ideal-QFT ones,
  `idealEnv.find nm = GE2021Paper.env.find nm`.  Not a list of spot checks — a universally
  quantified statement.  It covers, in one stroke:

  * the windowed multiplier at BOTH window sizes (`gMultiplicationRwLoaded`, `gMultiplyAddRwLoaded`
    — `wExp` = the paper's exponent window, `wMul` = its multiplication window);
  * the QROM address load and the lookup/lookup-add tables (`copyWindowTo`, `gLaAt`,
    `gLaRwAtLoaded`);
  * the carry-runway adder and the coset representation (`cosetPrepFromZero`);
  * and the frozen program's own semi-classical read, still present and untouched.

  ⇒ Combined with `QFTSwap.frozen_program_decomposes` / `ideal_program_decomposes`, "GE2021's
  algorithm with only the QFT changed" is now a theorem at BOTH levels: the top-level stage list,
  and the gadget environment every stage resolves through.

  ## §2/§3 — semantic readiness

  `lowers` in the seam's sense: the program has a genuine `BaseCom` channel, so `toBaseCom!`'s
  `.getD Com.cskip` never fires and no downstream statement is secretly about `Com.cskip`.
  §2 does it at the shipped instantiation; §3 removes the parameter pin — `lowerReadyUC` reads the
  UNEXPANDED program and is therefore independent of the variable environment, so ONE equation
  licenses the lowering at every parameter setting the paper's schedule could take.

  §3's `hcall` guard is checked to be SATISFIABLE rather than assumed: the live environment DROPS
  two gadgets (`cosetPrep`, `perPrimeBody` — the same two `genvLive` drops), and if either were
  reachable the instantiation would retain a `.call` and §3 would be vacuous at every fuel.

  ## ⚠★★★★★ WHAT IS **NOT** PROVED HERE — read before quoting anything

  **Semantic READINESS is not semantic CORRECTNESS.**  Everything below says the program HAS a
  well-formed quantum channel and that its non-QFT gadgets are the paper's.  Nothing below says:

  * that the modular exponentiation computes `g^e mod N`;
  * that the coherent ladder implements the inverse Fourier transform;
  * that any measurement outcome has any particular probability.

  That is the seam's `realizes` field, and it is OPEN — for this program exactly as it is for the
  frozen one (`Seam/MeasuredEndToEnd.lean` calls it "the entire remaining gap").  The ideal-QFT
  program is strictly better POSITIONED for it, because its exponent read is feed-forward free
  (`QFTSwap.idealRead_is_feedforward_free`) and `toBaseCom` discards the classical slot — but
  "better positioned" is not "closed", and this module does not close it.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ProgramLowers
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
  (lowerReady lowerReadyUC lowerReady_sound instantiated_program_lowers)
open FormalRV.Shor.Program.GE2021IdealQFT
  (ge2021IdealQFTFullShor ge2021IdealQFTFullShorInst ge2021IdealQFTGadgets idealEnv idealEnvG)

set_option autoImplicit false
-- ⚠⚠★★★★★ 2026-08-13, THE `numWinMul` PARAMETER SPLIT (`GE2021Paper.lean:385`) — **THE CAPACITY
-- WALL, AND HOW §2/§3 GOT OFF IT.  MEASURED, NOT INFERRED.**
--
-- The instantiated ideal program grew ~4× with the runway chain's own window count, and every
-- `lowerReady` / `hasCall` / `classicalOK` fact here USED TO BE `by rfl` over that whole term.  At
-- the DEFAULT 200000 heartbeats the ELABORATOR timed out at `whnf`; raising the budget cleared the
-- elaborator and moved the failure into the KERNEL — `(kernel) excessive memory consumption
-- detected` at `lake`'s `-M 8000` (`lakefile.toml:21`) on `idealQFTInst_lowerReady`,
-- `idealQFTInst_is_call_free`, `idealQFTInst_classicalOK` and `idealQFT_hcall_is_satisfiable`.
-- So it is a CAPACITY wall, not a budget wall, and a bigger number is NOT the repair.
--
-- The repair is §2.0: the whole-program reductions are gone, replaced by eight PER-STAGE
-- reductions plus a `.seq` homomorphism.  ⚠ No statement changed — §2 and §3 carry the same
-- theorems, with the same types, proved on a route the kernel can afford.
--
-- The heartbeat bump is retained because the per-stage modexp reduction still costs ~60 s of
-- elaborator `whnf`; without it the first error is a heartbeat timeout, which reads as "raise the
-- budget" and is the WRONG diagnosis.
set_option maxHeartbeats 2000000

/-! ## §1. ★★★★★ EVERYTHING EXCEPT THE QFT IS THE PAPER'S GADGET, VERBATIM -/

/-- **★★★★★ For EVERY gadget name other than the four ideal-QFT ones, the ideal program's
environment resolves exactly as the frozen program's does.**

`GadgetEnv.find` is `List.find?` (`GateLang.lean:408`), so prepending can only shadow a name it
collides with; the four new names collide with nothing (`QFTSwap.new_gadget_names_were_absent`).

⇒ Every arithmetic gadget the ideal program reaches — windowed multiplication at both window sizes,
the QROM address load, the lookup tables, the carry-runway adder, the coset preparation — IS the
frozen program's, not a copy that could drift. -/
theorem nonQFT_gadgets_resolve_identically (nm : String)
    (h1 : nm ≠ "gIdealIQFTRead") (h2 : nm ≠ "gIdealIQFT")
    (h3 : nm ≠ "gExpAllMeasure") (h4 : nm ≠ "gModExpIdealLoaded") :
    idealEnv.find nm = FormalRV.Shor.Program.GE2021Paper.env.find nm := by
  have e1 : ("gIdealIQFTRead" == nm) = false := by
    simp only [beq_eq_false_iff_ne]; exact fun hc => h1 hc.symm
  have e2 : ("gIdealIQFT" == nm) = false := by
    simp only [beq_eq_false_iff_ne]; exact fun hc => h2 hc.symm
  have e3 : ("gExpAllMeasure" == nm) = false := by
    simp only [beq_eq_false_iff_ne]; exact fun hc => h3 hc.symm
  have e4 : ("gModExpIdealLoaded" == nm) = false := by
    simp only [beq_eq_false_iff_ne]; exact fun hc => h4 hc.symm
  simp [FormalRV.Shor.Program.GE2021IdealQFT.idealEnv,
        FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets,
        GadgetEnv.find, List.find?, e1, e2, e3, e4]

/-- The paper's headline gadgets, named — so the general theorem above is legible rather than
merely true.  Each by `rfl` on the two environments.

`gMultiplicationRwLoaded` / `gMultiplyAddRwLoaded` carry BOTH window-size parameters (`wExp` for the
exponent window, `wMul` for the multiplication window); `copyWindowTo` is the QROM address load;
`gLaAt` / `gLaRwAtLoaded` are the lookup-add tables; `cosetPrepFromZero` is the coset
representation with oblivious carry runways. -/
theorem paper_arithmetic_is_shared :
    idealEnv.find "cosetPrepFromZero"
      = FormalRV.Shor.Program.GE2021Paper.env.find "cosetPrepFromZero"
    ∧ idealEnv.find "gMultiplicationRwLoaded"
      = FormalRV.Shor.Program.GE2021Paper.env.find "gMultiplicationRwLoaded"
    ∧ idealEnv.find "gMultiplyAddRwLoaded"
      = FormalRV.Shor.Program.GE2021Paper.env.find "gMultiplyAddRwLoaded"
    ∧ idealEnv.find "gLaRwAtLoaded"
      = FormalRV.Shor.Program.GE2021Paper.env.find "gLaRwAtLoaded"
    ∧ idealEnv.find "gLaAt"
      = FormalRV.Shor.Program.GE2021Paper.env.find "gLaAt"
    ∧ idealEnv.find "copyWindowTo"
      = FormalRV.Shor.Program.GE2021Paper.env.find "copyWindowTo"
    ∧ idealEnv.find "hadamards"
      = FormalRV.Shor.Program.GE2021Paper.env.find "hadamards" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.nonQFT_gadgets_resolve_identically
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.paper_arithmetic_is_shared

/-! ## §2.0 ⚠★★★★★ THE SPINE — §2 IS PROVED PER STAGE, NOT BY ONE WHOLE-PROGRAM REDUCTION

MEASURED, not inferred (2026-08-13, `-M 8000`, the value `lakefile.toml:21` ships):

* the instantiated ideal program is **30674** `Circ` nodes, of which **27661** are the modexp stage
  alone (`#eval` column below — untrusted evaluator, reported as a number and never as a proof);
* `lowerReady ge2021IdealQFTFullShorInst = true := rfl` dies with `(kernel) excessive memory
  consumption detected` after **98.9 s**, ALONE IN A FRESH PROCESS — so it is a peak-memory wall,
  not an accumulation across this module's four claims;
* the SAME 27661-node modexp stage, instantiated on its own, reduces without complaint, and all
  eight stages reduce in ONE process in **94.5 s**.

The cause is structural: the whole instantiated term is rooted at the goal, so every one of its
30674 nodes stays live for the entire traversal.  Per stage it does not.  §2.0 is therefore the
eight-leaf decomposition plus the three `.seq` homomorphisms — the kernel never holds more than
one stage at a time.

⚠ NOTHING IS WEAKENED.  §2's and §3's theorems keep their exact statements; only their proofs
moved.  `sane` is the CONJUNCTION of all three predicates, so a stage failing any one of them
fails here. -/

/-- `lowerReady` is a `.seq` homomorphism.  `rfl` on the constructor, at abstract circuits. -/
theorem lowerReady_seq (a b : Circ) : lowerReady (a ⨾ b) = (lowerReady a && lowerReady b) := rfl

/-- …and so is `hasCall`, disjunctively. -/
theorem hasCall_seq (a b : Circ) : (a ⨾ b).hasCall = (a.hasCall || b.hasCall) := rfl

/-- …and `classicalOK`. -/
theorem classicalOK_seq (a b : Circ) :
    (a ⨾ b).classicalOK = (a.classicalOK && b.classicalOK) := rfl

/-- **ONE `.seq` LEVEL COSTS ONE FUEL LEVEL** (`GateLang.lean:1217-1218`) — the fact the descending
fuels below are derived from, stated at ABSTRACT circuits so nothing can be evaluated away. -/
theorem inst_seq (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (f : Nat) (a b : Circ) :
    Circ.instantiate genv aenv (f + 1) env (a ⨾ b)
      = (Circ.instantiate genv aenv f env a ⨾ Circ.instantiate genv aenv f env b) := rfl

/-- **★★★★★ THE EIGHT-LEAF SPLIT, AT EIGHT ABSTRACT STAGES.**

`⨾` is `infixr`, so an 8-leaf chain is right-nested and each `.seq` costs one fuel level; the
INNERMOST `.seq` splits one level across BOTH its children, which is why leaves 7 and 8 share
59993.  The stages are ABSTRACT variables here, so nothing can be evaluated away and the `rfl`
succeeds only if every fuel literal is exactly the one `Circ.instantiate` assigns to that leaf.
(Independently derived, at the same fuels, by `StageNestInst.eight_leaf_nest_instantiates_at_descending_fuels`
— which cannot be reused here, because that module imports THIS one.) -/
theorem inst_eight_leaves (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv)
    (s1 s2 s3 s4 s5 s6 s7 s8 : Circ) :
    Circ.instantiate genv aenv 60000 env (s1 ⨾ s2 ⨾ s3 ⨾ s4 ⨾ s5 ⨾ s6 ⨾ s7 ⨾ s8)
      = (Circ.instantiate genv aenv 59999 env s1
         ⨾ Circ.instantiate genv aenv 59998 env s2
         ⨾ Circ.instantiate genv aenv 59997 env s3
         ⨾ Circ.instantiate genv aenv 59996 env s4
         ⨾ Circ.instantiate genv aenv 59995 env s5
         ⨾ Circ.instantiate genv aenv 59994 env s6
         ⨾ Circ.instantiate genv aenv 59993 env s7
         ⨾ Circ.instantiate genv aenv 59993 env s8) := rfl

/-! ### The eight stages, as data.

⚠ These are RAW `.call` leaves and NO stage fact is stated on them — every fact below is under
`Circ.instantiate`.  Their only job is to name the leaves so the split is legible; the `rfl` in
`ideal_program_is_its_eight_leaves` is what pins them to the shipped program, so a mistyped
argument list cannot pass unnoticed.  They are `QFTSwap.ideal_program_decomposes`' stages, in the
same order as `StageNest.idealStages`. -/

/-- Stage 1 — the accumulator's coset/runway preparation from |0…0⟩. -/
def idealStage1 : Circ := Circ.call "cosetPrepFromZero"
  [GExpr.var "bits", GExpr.var "cm", GExpr.var "N", GExpr.var "Ninv", GExpr.lit 1,
   GExpr.var "pBase", GExpr.var "accBase", GExpr.var "addBase"] MapExpr.idM

/-- Stage 2 — the work register's, storing zero. -/
def idealStage2 : Circ := Circ.call "cosetPrepFromZero"
  [GExpr.var "bits", GExpr.var "cm", GExpr.var "N", GExpr.var "Ninv", GExpr.lit 0,
   GExpr.var "wBase", GExpr.var "accBase", GExpr.var "addBase"] MapExpr.idM

/-- Stage 3 — ★ the ideal QFT, part one: the WHOLE exponent register into uniform superposition. -/
def idealStage3 : Circ := Circ.call "hadamards"
  [GExpr.var "expWire", GExpr.mul (GExpr.var "numMults") (GExpr.var "wExp")] MapExpr.idM

/-- Stage 4 — hold the lookup control at |1⟩. -/
def idealStage4 : Circ := Circ.X (GExpr.var "ctrl")

/-- Stage 5 — the windowed carry-runway modular exponentiation.  ⚠ THE 18-ARGUMENT CALL: this is
where `numWinMul` enters, and it is `QFTSwap.idealModExp` itself rather than a copy, so a re-split
of the window parameters cannot drift away from this module. -/
def idealStage5 : Circ := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap.idealModExp

/-- Stage 6 — ★ the ideal QFT, part two: the coherent inverse QFT, once, over the full register. -/
def idealStage6 : Circ := Circ.call "gIdealIQFT"
  [GExpr.var "wExp", GExpr.var "expWire", GExpr.var "numMults", GExpr.var "nA"] MapExpr.idM

/-- Stage 7 — read the exponent register. -/
def idealStage7 : Circ := Circ.call "gExpAllMeasure"
  [GExpr.var "wExp", GExpr.var "expWire", GExpr.var "recBase", GExpr.var "numMults"] MapExpr.idM

/-- Stage 8 — measure the accumulation register (`QFTSwap.readoutStage` itself). -/
def idealStage8 : Circ := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap.readoutStage

/-- **★★★★★ THE SPLIT IS THE SHIPPED PROGRAM'S OWN.**

`rfl` against `ge2021IdealQFTFullShor` itself.  A wrong argument list, a wrong order, or a dropped
stage fails here — so §2.0's per-stage facts cannot be about a program other than the one §2 and §3
speak about. -/
theorem ideal_program_is_its_eight_leaves :
    ge2021IdealQFTFullShor
      = (idealStage1 ⨾ idealStage2 ⨾ idealStage3 ⨾ idealStage4
         ⨾ idealStage5 ⨾ idealStage6 ⨾ idealStage7 ⨾ idealStage8) := rfl

/-- **THE ONE-TRAVERSAL PROFILE.**  All three of §2's predicates in a single declaration, so the
expensive stage is expanded ONCE per environment rather than three times. -/
def sane (c : Circ) : Bool := lowerReady c && !c.hasCall && c.classicalOK

/-- …and it is genuinely the conjunction: `sane` gives back all three facts, none weakened. -/
theorem sane_iff (c : Circ) :
    sane c = true ↔ (lowerReady c = true ∧ c.hasCall = false ∧ c.classicalOK = true) := by
  simp [sane, Bool.and_eq_true, and_assoc]

/-- `sane` composes over `.seq` — the glue that turns eight per-stage facts into one program fact,
through the three homomorphisms above and nothing else. -/
theorem sane_seq (a b : Circ) (ha : sane a = true) (hb : sane b = true) : sane (a ⨾ b) = true := by
  obtain ⟨la, ca, oa⟩ := (sane_iff a).mp ha
  obtain ⟨lb, cb, ob⟩ := (sane_iff b).mp hb
  refine (sane_iff _).mpr ⟨?_, ?_, ?_⟩
  · rw [lowerReady_seq, la, lb]; rfl
  · rw [hasCall_seq, ca, cb]; rfl
  · rw [classicalOK_seq, oa, ob]; rfl

/-- The `hasCall`-only version, for §3 (where `lowerReady` comes from the library rule instead). -/
theorem hasCall_seq_false (a b : Circ) (ha : a.hasCall = false) (hb : b.hasCall = false) :
    (a ⨾ b).hasCall = false := by rw [hasCall_seq, ha, hb]; rfl

/-- **THE INSTANTIATED PROGRAM, SPLIT.**  `ge2021IdealQFTFullShorInst` is the shipped instantiation
(`GE2021IdealQFT.lean:260`), and this is it as eight independently-instantiated leaves. -/
theorem inst_is_the_eight_instantiated_leaves :
    ge2021IdealQFTFullShorInst
      = (Circ.instantiate idealEnv arrs 59999 idealEnvG idealStage1
         ⨾ Circ.instantiate idealEnv arrs 59998 idealEnvG idealStage2
         ⨾ Circ.instantiate idealEnv arrs 59997 idealEnvG idealStage3
         ⨾ Circ.instantiate idealEnv arrs 59996 idealEnvG idealStage4
         ⨾ Circ.instantiate idealEnv arrs 59995 idealEnvG idealStage5
         ⨾ Circ.instantiate idealEnv arrs 59994 idealEnvG idealStage6
         ⨾ Circ.instantiate idealEnv arrs 59993 idealEnvG idealStage7
         ⨾ Circ.instantiate idealEnv arrs 59993 idealEnvG idealStage8) := by
  show Circ.instantiate idealEnv arrs 60000 idealEnvG ge2021IdealQFTFullShor = _
  rw [ideal_program_is_its_eight_leaves, inst_eight_leaves]

/-! ### The eight per-stage kernel reductions.  Each is one `rfl`; none holds the whole program. -/

theorem idealStage1_sane : sane (Circ.instantiate idealEnv arrs 59999 idealEnvG idealStage1) = true :=
  rfl
theorem idealStage2_sane : sane (Circ.instantiate idealEnv arrs 59998 idealEnvG idealStage2) = true :=
  rfl
theorem idealStage3_sane : sane (Circ.instantiate idealEnv arrs 59997 idealEnvG idealStage3) = true :=
  rfl
theorem idealStage4_sane : sane (Circ.instantiate idealEnv arrs 59996 idealEnvG idealStage4) = true :=
  rfl
/-- ⚠ THE EXPENSIVE ONE — 27661 of the program's 30674 nodes.  It is the whole reason §2.0 exists. -/
theorem idealStage5_sane : sane (Circ.instantiate idealEnv arrs 59995 idealEnvG idealStage5) = true :=
  rfl
theorem idealStage6_sane : sane (Circ.instantiate idealEnv arrs 59994 idealEnvG idealStage6) = true :=
  rfl
theorem idealStage7_sane : sane (Circ.instantiate idealEnv arrs 59993 idealEnvG idealStage7) = true :=
  rfl
theorem idealStage8_sane : sane (Circ.instantiate idealEnv arrs 59993 idealEnvG idealStage8) = true :=
  rfl

/-- **★★★★★ THE WHOLE PROGRAM'S PROFILE, ASSEMBLED FROM THE STAGES.**

Seven `sane_seq` steps over eight per-stage facts.  This is §2's entire kernel content; the three
theorems below are projections of it. -/
theorem idealQFTInst_sane : sane ge2021IdealQFTFullShorInst = true := by
  rw [inst_is_the_eight_instantiated_leaves]
  exact sane_seq _ _ idealStage1_sane (sane_seq _ _ idealStage2_sane
    (sane_seq _ _ idealStage3_sane (sane_seq _ _ idealStage4_sane
      (sane_seq _ _ idealStage5_sane (sane_seq _ _ idealStage6_sane
        (sane_seq _ _ idealStage7_sane idealStage8_sane))))))

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.lowerReady_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.hasCall_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.classicalOK_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.inst_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.inst_eight_leaves
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage1
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage2
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage3
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage4
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage5
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage6
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage7
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage8
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.ideal_program_is_its_eight_leaves
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.hasCall_seq_false
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.inst_is_the_eight_instantiated_leaves
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage1_sane
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage2_sane
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage3_sane
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage4_sane
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage5_sane
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage6_sane
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage7_sane
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage8_sane
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFTInst_sane

-- ⚠ UNTRUSTED EVALUATOR COLUMN (`#eval` runs Lean's compiled evaluator, creates no declaration and
-- is invisible to `#verify_clean`).  GATE 5, the arity probe: `GadgetDef.params.zip args`
-- TRUNCATES, so an 18-argument call against a 17-parameter gadget mis-binds SILENTLY.  Every one
-- of these must print `true`.
#eval ge2021IdealQFTFullShor.callsWellFormed idealEnv
#eval idealStage1.callsWellFormed idealEnv
#eval idealStage2.callsWellFormed idealEnv
#eval idealStage3.callsWellFormed idealEnv
#eval idealStage4.callsWellFormed idealEnv
#eval idealStage5.callsWellFormed idealEnv
#eval idealStage6.callsWellFormed idealEnv
#eval idealStage7.callsWellFormed idealEnv
#eval idealStage8.callsWellFormed idealEnv

/-! ## §2. Semantic readiness at the shipped instantiation -/

/-- Every leaf has a `toBaseCom` arm, and no `.call` / `.inv` / `.prim` survives instantiation.

⚠ PROOF ROUTE CHANGED 2026-08-13 (statement unchanged): projected out of §2.0's per-stage
assembly, because the whole-program `rfl` exceeds the kernel's memory budget. -/
theorem idealQFTInst_lowerReady : lowerReady ge2021IdealQFTFullShorInst = true :=
  ((sane_iff _).mp idealQFTInst_sane).1

/-- ⚠ NON-VACUITY — the program is fully expanded, so §2's `isSome` is about a real circuit and not
about `Circ.skip`. -/
theorem idealQFTInst_is_call_free : ge2021IdealQFTFullShorInst.hasCall = false :=
  ((sane_iff _).mp idealQFTInst_sane).2.1

/-- **★★★★★ `lowers`, DISCHARGED — at every `dim`, `aenv`, `env`, `off`.**

The ideal-QFT program has a genuine `BaseCom` channel, so `toBaseCom!`'s `.getD Com.cskip` never
fires.  `lowerReady` mentions no configuration, so one equation covers them all. -/
theorem idealQFT_program_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (ge2021IdealQFTFullShorInst.toBaseCom aenv dim env off).isSome = true :=
  lowerReady_sound dim aenv _ idealQFTInst_lowerReady env off

/-- ⚠ The CLASSICAL value rail is undefined on this program, exactly as on the frozen one — both
contain `H`.  Recorded so nobody reaches for `applyNat` to give the program semantics. -/
theorem idealQFTInst_is_not_classically_evaluable :
    ge2021IdealQFTFullShorInst.applyNatDefined = false := rfl

/-- ★ **Every `measure q c` stores into the slot named by its own wire.**

`GateLangLower` states this as a precondition; violating it would make a later `cif` measure an
unrelated data wire.  It matters here because the ideal program still measures — in the exponent
readout and the accumulator readout — even though its QFT does not. -/
theorem idealQFTInst_classicalOK : ge2021IdealQFTFullShorInst.classicalOK = true :=
  ((sane_iff _).mp idealQFTInst_sane).2.2

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFTInst_lowerReady
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFTInst_is_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFT_program_lowers
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFTInst_is_not_classically_evaluable
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFTInst_classicalOK

/-! ## §3. ★★★★★ `lowers` AT EVERY PARAMETER SETTING

§2 is pinned to `idealEnvG` (a toy `N = 15`).  The paper's schedule is not that, so a `lowers`
pinned to one environment could never meet it.  `lowerReadyUC` is evaluated on the UNEXPANDED
program and is therefore env-independent: one `rfl` covers every setting at once. -/

/-- The live gadget environment: those gadgets that are themselves lowerable.  Mirrors
`GE2021LiveEnvLowering.genvLive`'s construction, so the library hypothesis is free. -/
def idealEnvLive : GadgetEnv := idealEnv.filter (fun d => lowerReadyUC d.body)

/-- The library hypothesis, discharged by construction: every member of a filter satisfies the
filter's predicate, so this survives any future edit to the environment. -/
theorem idealEnvLive_hlib : ∀ d ∈ idealEnvLive, lowerReadyUC d.body = true :=
  fun _ hd => (List.mem_filter.mp hd).2

/-- **THE UNEXPANDED IDEAL-QFT PROGRAM IS `lowerReadyUC`** — env-independent, so it licenses the
lowering at EVERY variable environment. -/
theorem idealQFT_lowerReadyUC : lowerReadyUC ge2021IdealQFTFullShor = true := rfl

/-- **★★★★★ `lowers`, AT AN ARBITRARY VARIABLE ENVIRONMENT, FUEL, DIMENSION AND OFFSET.**

Once the instantiation is call-free, the ideal-QFT program has a genuine `BaseCom` channel there. -/
theorem idealQFT_program_lowers_at (V : VarEnv) (aenv : ArrEnv) (dim fuel off : Nat)
    (hcall : (Circ.instantiate idealEnvLive aenv fuel V ge2021IdealQFTFullShor).hasCall = false) :
    ((Circ.instantiate idealEnvLive aenv fuel V ge2021IdealQFTFullShor).toBaseCom
        aenv dim V off).isSome = true :=
  instantiated_program_lowers idealEnvLive aenv dim idealEnvLive_hlib fuel V
    ge2021IdealQFTFullShor idealQFT_lowerReadyUC hcall off

/-! ### §3's eight per-stage reductions, in the LIVE environment.

Same decomposition as §2.0, different gadget environment: `idealEnvLive` rather than `idealEnv`.
Each is one `rfl`; the kernel never holds the whole live instantiation. -/

theorem liveStage1_call_free :
    (Circ.instantiate idealEnvLive arrs 59999 idealEnvG idealStage1).hasCall = false := rfl
theorem liveStage2_call_free :
    (Circ.instantiate idealEnvLive arrs 59998 idealEnvG idealStage2).hasCall = false := rfl
theorem liveStage3_call_free :
    (Circ.instantiate idealEnvLive arrs 59997 idealEnvG idealStage3).hasCall = false := rfl
theorem liveStage4_call_free :
    (Circ.instantiate idealEnvLive arrs 59996 idealEnvG idealStage4).hasCall = false := rfl
/-- ⚠ THE EXPENSIVE ONE, again — and the one that carries `numWinMul`. -/
theorem liveStage5_call_free :
    (Circ.instantiate idealEnvLive arrs 59995 idealEnvG idealStage5).hasCall = false := rfl
theorem liveStage6_call_free :
    (Circ.instantiate idealEnvLive arrs 59994 idealEnvG idealStage6).hasCall = false := rfl
theorem liveStage7_call_free :
    (Circ.instantiate idealEnvLive arrs 59993 idealEnvG idealStage7).hasCall = false := rfl
theorem liveStage8_call_free :
    (Circ.instantiate idealEnvLive arrs 59993 idealEnvG idealStage8).hasCall = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.liveStage1_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.liveStage2_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.liveStage3_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.liveStage4_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.liveStage5_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.liveStage6_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.liveStage7_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.liveStage8_call_free

/-- ⚠★★★★★ **§3's `hcall` GUARD IS SATISFIABLE** — kernel-checked, not assumed.

`idealEnvLive` DROPS two gadgets (`cosetPrep`, `perPrimeBody` — the same two `genvLive` drops).  Had
either been reachable from the ideal-QFT program, the instantiation would retain a `.call`,
`hasCall` would be `true` at every fuel, and `idealQFT_program_lowers_at` would be VACUOUS.  It is
not: the program instantiates call-free in the live environment.

⚠ PROOF ROUTE CHANGED 2026-08-13 (statement unchanged): assembled from §3's eight per-stage
reductions in the LIVE environment, for the §2.0 capacity reason. -/
theorem idealQFT_hcall_is_satisfiable :
    (Circ.instantiate idealEnvLive arrs 60000 idealEnvG ge2021IdealQFTFullShor).hasCall = false := by
  rw [ideal_program_is_its_eight_leaves, inst_eight_leaves]
  exact hasCall_seq_false _ _ liveStage1_call_free (hasCall_seq_false _ _ liveStage2_call_free
    (hasCall_seq_false _ _ liveStage3_call_free (hasCall_seq_false _ _ liveStage4_call_free
      (hasCall_seq_false _ _ liveStage5_call_free (hasCall_seq_false _ _ liveStage6_call_free
        (hasCall_seq_false _ _ liveStage7_call_free liveStage8_call_free))))))

/-- ...and the resulting instantiation is genuinely lowerable, so the witness above is not merely
call-free by being empty. -/
theorem idealQFT_live_instantiation_lowers (dim : Nat) (off : Nat) :
    ((Circ.instantiate idealEnvLive arrs 60000 idealEnvG ge2021IdealQFTFullShor).toBaseCom
        arrs dim idealEnvG off).isSome = true :=
  idealQFT_program_lowers_at idealEnvG arrs dim 60000 off idealQFT_hcall_is_satisfiable

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealEnvLive_hlib
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFT_lowerReadyUC
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFT_program_lowers_at
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFT_hcall_is_satisfiable
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFT_live_instantiation_lowers

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
