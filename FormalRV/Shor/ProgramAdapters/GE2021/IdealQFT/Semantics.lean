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

/-! ## §2. Semantic readiness at the shipped instantiation -/

/-- Every leaf has a `toBaseCom` arm, and no `.call` / `.inv` / `.prim` survives instantiation. -/
theorem idealQFTInst_lowerReady : lowerReady ge2021IdealQFTFullShorInst = true := rfl

/-- ⚠ NON-VACUITY — the program is fully expanded, so §2's `isSome` is about a real circuit and not
about `Circ.skip`. -/
theorem idealQFTInst_is_call_free : ge2021IdealQFTFullShorInst.hasCall = false := rfl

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
theorem idealQFTInst_classicalOK : ge2021IdealQFTFullShorInst.classicalOK = true := rfl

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

/-- ⚠★★★★★ **§3's `hcall` GUARD IS SATISFIABLE** — kernel-checked, not assumed.

`idealEnvLive` DROPS two gadgets (`cosetPrep`, `perPrimeBody` — the same two `genvLive` drops).  Had
either been reachable from the ideal-QFT program, the instantiation would retain a `.call`,
`hasCall` would be `true` at every fuel, and `idealQFT_program_lowers_at` would be VACUOUS.  It is
not: the program instantiates call-free in the live environment. -/
theorem idealQFT_hcall_is_satisfiable :
    (Circ.instantiate idealEnvLive arrs 60000 idealEnvG ge2021IdealQFTFullShor).hasCall = false :=
  rfl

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
