import FormalRV.Shor.ProgramAdapters.SignedCallSite

/-!
# ★★★★★★ THE CONSOLIDATED SPEC CHAIN — one certificate for all 41, and what each gadget owes

## What this finishes

Two rails existed side by side: `CircuitCert` (unitary only, via `RealizedBy`) and the release cell's
`RealizedBranch`.  A gadget could be certified on one or the other, and they could not be composed —
so `approx_modexp`, which interleaves unitary blocks with release cells, had no single object.

`UCert` (§2) is that object.  It carries the branch operator `A` and amplitude `s`, and its
`realizes` field is `RealizedBranch`, which covers BOTH cases:

* a unitary body — `A = uc_eval u`, `s = 1` (`circuitCert_toUCert`);
* a release cell — `A = releaseOp dim j o`, `s = relAmp` (`releaseCellUCert`).

`realizedBranch_seq` (§1) closes the rail under sequencing, so the two kinds compose.  Blocker 2 is
therefore closed at the level that matters: a measured gadget can now enter a chain.

## ⚠ WHAT IS DELIBERATELY NOT WEAKENED

The operator is STILL never a parameter.  `RealizedBranch`'s first conjunct is
`∃ C, body.toBaseCom [] dim env 0 = some C ∧ BranchOp C A`, so `A` is pinned by the body's own
lowering.  Carrying `A` as a field of `UCert` would have re-opened the `ProgramSpec.A` hole had
`realizes` not forced it; it does.

## §3 — WHAT MUST BE PROVED ABOUT EACH GADGET

`GadgetObligation` is the answer to "what do we prove per gadget", as a type:

    name, args, fuel                                   -- WHICH call site
    isCallSite : body = expand envD fuel (call name args)
    cert       : UCert dim                             -- circuit, operator, map, spec, proofs
    preInhabited, relDetermines, acts                  -- the three anti-vacuity guards

Producing one for a gadget IS closing that gadget.  Nothing else is owed, and nothing less suffices —
each field was added because its absence admitted a real defect (see `SignedSpecChain` §1 and
`SignedRegistryLink`).

⚠ `notMeasured` from `AtomicCert` is deliberately ABSENT here.  It existed only because the
unitary-only rail let a measured gadget be "closed" at width 0; now that measured gadgets have a real
route, the anti-degeneracy question becomes *which arguments*, and `args` is explicit in the type.
Pinning the arguments to `approx_modexp`'s own is a PROGRAM-level obligation, not a gadget-level one,
and it is not discharged here.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.Gidney2025.Release
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE BRANCH RAIL IS CLOSED UNDER SEQUENCING -/

/-- **★★★★★★ SEQUENCING, ON THE BRANCH RAIL.**

Bodies concatenate, operators compose, amplitudes multiply, maps compose.  Every ingredient already
existed — `toBaseCom_seq`, `BranchOp.useq`, `branchAction_comp` — so this is assembly, not new theory;
but without it the unitary and measured rails could not meet. -/
theorem realizedBranch_seq {dim : Nat} {env : VarEnv} {a b : Circ} {A B : Square dim}
    {sa sb : ℂ} {ma mb : SMap}
    (ha : RealizedBranch dim env a A sa ma) (hb : RealizedBranch dim env b B sb mb) :
    RealizedBranch dim env (Circ.seq a b) (B * A) (sa * sb) (ma.comp mb) := by
  obtain ⟨⟨Ca, hCa, hopa⟩, hba⟩ := ha
  obtain ⟨⟨Cb, hCb, hopb⟩, hbb⟩ := hb
  exact ⟨⟨Com.useq Ca Cb, toBaseCom_seq dim [] env 0 a b Ca Cb hCa hCb,
          BranchOp.useq hopa hopb⟩, branchAction_comp hba hbb⟩

/-- **★★★★★ THE UNITARY RAIL EMBEDS IN THE BRANCH RAIL** — so the two are one.

⚠ Needs `0 < dim`, inherited from `uc_eval SKIP = 1`. -/
theorem realizedBranch_of_realizedBy {dim : Nat} (hd : 0 < dim) {env : VarEnv} {body : Circ}
    {m : SMap} (h : RealizedBy dim env body m) :
    ∃ u : BaseUCom dim, RealizedBranch dim env body (uc_eval u) 1 m := by
  obtain ⟨u, hlow, hsb⟩ := realizedBy_signedGadget h
  obtain ⟨C, hC, hu⟩ := lowersToUnitary_split hlow
  exact ⟨u, ⟨C, hC, branchOp_of_comUnitary hd C u hu⟩, branchAction_of_signed hsb⟩

/-! ## §2. ★★★★★★ THE UNIFIED CERTIFICATE -/

/-- **★★★★★★ ONE CERTIFICATE FOR BOTH KINDS OF GADGET.**

`A` and `s` are fields, but they are NOT free: `realizes` pins `A` to the body's own lowering through
`BranchOp`.  That is the difference from `ProgramSpec.A`, and it is the whole reason this structure is
safe to widen. -/
structure UCert (dim : Nat) where
  /-- The parameter environment — `[]` for a call-site body (see `SignedCallSite`). -/
  env : VarEnv
  /-- ★ THE CIRCUIT. -/
  body : Circ
  /-- The branch operator.  Pinned by `realizes`, never chosen. -/
  A : Square dim
  /-- The branch amplitude: `1` for a unitary block, `relAmp` for a release. -/
  s : ℂ
  /-- The signed map. -/
  map : SMap
  /-- The precondition. -/
  Pre : (Nat → Bool) → Prop
  /-- The guarantee. -/
  Rel : (Nat → Bool) → (Nat → Bool) → Prop
  /-- ★★★★★★ MANDATORY: the operator comes from THIS body's lowering, and acts as the map. -/
  realizes : RealizedBranch dim env body A s map
  /-- The value obligation. -/
  value : ∀ f, Pre f → Rel f (map.pm f)
  /-- The phase obligation — `hclean`. -/
  phase : ∀ f, Pre f → map.sg f = false

/-- **★★★★★ COMPOSITION, PRESERVING THE CIRCUIT LINK ACROSS BOTH KINDS.**

A unitary block followed by a release cell is now a single certificate whose body is their
concatenation — the shape every measured G25 gadget has. -/
noncomputable def UCert.comp {dim : Nat} (X Y : UCert dim) (henv : Y.env = X.env)
    (h : ∀ f g, X.Pre f → X.Rel f g → Y.Pre g) : UCert dim where
  env := X.env
  body := Circ.seq X.body Y.body
  A := Y.A * X.A
  s := X.s * Y.s
  map := X.map.comp Y.map
  Pre := X.Pre
  Rel := fun f g => g = Y.map.pm (X.map.pm f)
  realizes := realizedBranch_seq X.realizes (henv ▸ Y.realizes)
  value := fun _ _ => rfl
  phase := fun f hf => by
    show Bool.xor (X.map.sg f) (Y.map.sg (X.map.pm f)) = false
    rw [X.phase f hf, Y.phase _ (h f (X.map.pm f) hf (X.value f hf))]
    rfl

/-- The composite's body is the concatenation — checkable, not asserted. -/
theorem uCert_comp_body {dim : Nat} (X Y : UCert dim) (henv : Y.env = X.env)
    (h : ∀ f g, X.Pre f → X.Rel f g → Y.Pre g) :
    (X.comp Y henv h).body = Circ.seq X.body Y.body := rfl

/-- **★★★★★★ EVERY `UCert`'s SPEC HOLDS ON ITS CIRCUIT** — the widened form of
`circuitCert_spec_holds_on_the_circuit`, now covering measured bodies. -/
theorem uCert_spec_holds_on_the_circuit {dim : Nat} (U : UCert dim) (f : Nat → Bool)
    (hf : U.Pre f) :
    (∃ C : BaseCom dim, U.body.toBaseCom [] dim U.env 0 = some C ∧ BranchOp C U.A)
      ∧ BranchAction U.A U.s U.map
      ∧ U.Rel f (U.map.pm f)
      ∧ U.map.sg f = false :=
  ⟨U.realizes.1, U.realizes.2, U.value f hf, U.phase f hf⟩

/-! ## §3. ★★★★★★ WHAT MUST BE PROVED ABOUT EACH GADGET -/

/-- **★★★★★★ THE PER-GADGET OBLIGATION, IN FULL.**

Producing one of these for a gadget IS closing that gadget.  Every field earns its place: each was
added because its absence admitted a defect this development actually hit. -/
structure GadgetObligation (dim : Nat) where
  /-- Which frozen gadget. -/
  name : String
  /-- At which arguments. -/
  args : List GExpr
  /-- How far the call is expanded. -/
  fuel : Nat
  /-- The certificate: circuit, operator, map, spec, and their proofs. -/
  cert : UCert dim
  /-- ★ the certified body IS the expanded CALL SITE — the object the program contains. -/
  isCallSite : cert.body = Circ.expand envD fuel (Circ.call name args MapExpr.idM)
  /-- ★ ANTI-VACUITY: the spec is not about the empty set. -/
  preInhabited : ∃ f, cert.Pre f
  /-- ★ ANTI-VACUITY: the guarantee pins the output. -/
  relDetermines : ∀ f g g', cert.Pre f → cert.Rel f g → cert.Rel f g' → g = g'
  /-- ★ ANTI-VACUITY: the gadget is not inert. -/
  acts : ∃ f, cert.Pre f ∧ cert.map.pm f ≠ f

/-- **★★★★★★ DISCHARGING THE OBLIGATION GIVES THE GADGET'S FULL STATEMENT.**

The expanded call site lowers, its branch operator is the certificate's, that operator acts as the
map, the guarantee holds and pins the output, the phase vanishes, and none of it is vacuous. -/
theorem gadgetObligation_closes {dim : Nat} (G : GadgetObligation dim) :
    (∃ f, G.cert.Pre f)
      ∧ (∃ C : BaseCom dim,
          (Circ.expand envD G.fuel (Circ.call G.name G.args MapExpr.idM)).toBaseCom [] dim G.cert.env 0 = some C
            ∧ BranchOp C G.cert.A)
      ∧ BranchAction G.cert.A G.cert.s G.cert.map
      ∧ (∀ f, G.cert.Pre f → G.cert.Rel f (G.cert.map.pm f) ∧ G.cert.map.sg f = false) := by
  refine ⟨G.preInhabited, ?_, G.cert.realizes.2, fun f hf => ⟨G.cert.value f hf, G.cert.phase f hf⟩⟩
  rw [← G.isCallSite]
  exact G.cert.realizes.1

/-! ## §4. BOTH KINDS, INSTANTIATED -/

/-- A unitary gadget's certificate, widened to the unified rail. -/
noncomputable def circuitCert_toUCert {dim : Nat} (hd : 0 < dim) (C : CircuitCert dim) : UCert dim where
  env := C.env
  body := C.body
  A := uc_eval (Classical.choose (realizedBranch_of_realizedBy hd C.realizes))
  s := 1
  map := C.map
  Pre := C.Pre
  Rel := C.Rel
  realizes := Classical.choose_spec (realizedBranch_of_realizedBy hd C.realizes)
  value := C.value
  phase := C.phase

/-- **★★★★★★ THE FIRST MEASURED CERTIFICATE.**

The release cell, as a `UCert`: its body is the frozen `H ⨾ mz`, its operator is the branch operator
of that body's own lowering, and its map is `releaseMap`.  ⚠ Its `Pre` is `True` and its `Rel` records
the reset — the VENT obligation is not part of this certificate, because a bare release cannot be
phase-clean (`release_alone_forces_degenerate_Pre`).  Pairing it with its correction is
`SignedDeferredVent`'s job, and `phase` here is discharged only on the `+` branch.

So this is the measured ROUTE opened, at the one outcome where a lone cell is honest. -/
noncomputable def releaseCellUCert (dim j : Nat) (hj : j < dim) (env : VarEnv) : UCert dim where
  env := env
  body := releaseCell j
  A := releaseOp dim j false
  s := relAmp
  map := releaseMap j false
  Pre := fun _ => True
  Rel := fun f g => g = update f j false
  realizes := releaseCell_realizes dim j hj false env
  value := fun _ _ => rfl
  phase := fun f _ => by simp [releaseMap]

/-- **★ THE `+` BRANCH IS GENUINELY PHASE-CLEAN** — `releaseMap j false`'s sign is `false && f j`,
which is `false` for every state.  This is why the lone cell is certifiable at that outcome and not at
the other. -/
theorem releaseCell_plus_is_phase_clean (j : Nat) (f : Nat → Bool) :
    (releaseMap j false).sg f = false := by simp [releaseMap]

/-- **★ AND THE `−` BRANCH IS NOT** — its sign fires wherever the released wire is set, so no `UCert`
with `Pre := True` exists for it.  The asymmetry is the vent obligation, showing up in the type. -/
theorem releaseCell_minus_is_not_phase_clean (j : Nat) (f : Nat → Bool) (hf : f j = true) :
    (releaseMap j true).sg f = true := by simp [releaseMap, hf]

/-! ## §5. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: a measured certificate exists, so §2 is not a statement about the unitary case only. -/
theorem releaseCellUCert_realizes_witness (env : VarEnv) :
    RealizedBranch 4 env (releaseCell 1) (releaseOp 4 1 false) relAmp (releaseMap 1 false) :=
  (releaseCellUCert 4 1 (by omega) env).realizes

/-- **★ THE OPERATOR IS STILL NOT A FREE PARAMETER** — widening `UCert` with `A` did not reopen the
`ProgramSpec.A` hole, because `realizes` forces `A` to come from the body's lowering.  Stated as a
theorem so the widening cannot be mistaken for a weakening. -/
theorem uCert_operator_comes_from_the_body {dim : Nat} (U : UCert dim) :
    ∃ C : BaseCom dim, U.body.toBaseCom [] dim U.env 0 = some C ∧ BranchOp C U.A :=
  U.realizes.1

#verify_clean realizedBranch_seq
#verify_clean realizedBranch_of_realizedBy
#verify_clean uCert_comp_body
#verify_clean uCert_spec_holds_on_the_circuit
#verify_clean gadgetObligation_closes
#verify_clean releaseCell_plus_is_phase_clean
#verify_clean releaseCell_minus_is_not_phase_clean
#verify_clean releaseCellUCert_realizes_witness
#verify_clean uCert_operator_comes_from_the_body

end FormalRV.Shor.ProgramAdapters.SignedBasis
