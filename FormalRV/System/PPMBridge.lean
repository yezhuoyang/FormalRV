import FormalRV.QEC.Semantics.PPMLayerCompat
import FormalRV.QEC.LogicalLayout.Labeling
import FormalRV.System.VM
import FormalRV.Verifier.ProofGate

/-!
# What the FTQ VM can audit about a parallel PPM layer

This module relates the PPM layering check `ppmCompat` to what the system VM checks. Anticommuting Pauli
products must share a wire (`shares_wire_of_not_commF`), so the VM refuses every layer that `ppmCompat`
refuses (`vm_refuses_what_ppmCompat_refuses`). The converse fails in general: the occupancy of a
measurement depends only on its wire list (`measure_occ_depends_only_on_qubits`), so the VM cannot tell a
compatible pair from an incompatible one on the same wires (`good_and_bad_emit_the_same_trace`). The
module packages a layered PPM program with its obligation as a field (`LayeredPPM`) and shows what the VM
does certify, such as `layer_admitted_of_pairwise` for pairwise disjoint sites. The Lean-side fact it
starts from is `QEC/Semantics/PPMLayerCompat.lean`: the teleport block's two measurements anticommute,
so `layeringOK ppmCompat` refuses to put them in one surgery layer.

## Commutation is absent from the IR

`Occ` records qubits, start and duration and has no field for an axis, so the commuting pair
`Z₀Z₄ ‖ Z₂Z₄` and the anticommuting pair `Z₀Z₄ ‖ X₂X₄` are the same `Trace`: the VM cannot return
different verdicts because it is not given different programs. The axis is erased three times on the
shipped path: `LogicalOp` carries one `axis` for the whole operator (`QEC/Parametric/Syntax.lean`),
`schedStmt` (`System/Compile.lean`) emits `kind := .measure 0` at both of its measuring arms, and
`SysOpKind.measure` holds only that one `Nat`.

## Scope of the transfer

If a merge's `SysOp` names the full support, `layer_refused_of_incompatible_pair` holds at any layer
width, via `commF_of_disjoint_support`, so ownership is a conservative proxy that never admits a layer
`ppmCompat` rejects. That is all it means:

- it is conservative relative to `ppmCompat`, which is itself only necessary, not sufficient;
- it is not faithful: `commuting_pair_also_refused` exhibits a commuting pair refused for sharing a
  patch (over-refusal is the safe direction);
- `ppmCompat` accepts two `.useCCZ` on the same qubits, since `stmtAxes` is empty off the measurement
  constructors; ownership refuses them only because the sites come from `Labeling.stmtQubits`
  (`useCCZ_pair_accepted_by_ppmCompat_refused_by_ownership`), which is why this module defines no site
  function of its own.

`cczOps` (`System/Compile.lean`) names one data wire and one magic wire per block, not three. The
`take 1` naming `oneSiteNaming` is a proxy for that style of under-naming, not `cczOps` itself; on it,
`onesite_admits_an_anticommuting_pair` exhibits an anticommuting co-scheduled pair that ownership admits.

## Not claimed

Nothing here prices anything: no cost, footprint, `admits` or cycle count is computed from a
`LayeredPPM`. There is no cross-layer conflict-freedom theorem: §7 proves admission within a layer,
and separation between layers comes from the emission schedule, not from a theorem here; routing,
connectivity and qLDPC ancilla blocks remain unmodelled (`docs/design/SYSTEM_MODEL_ASSUMPTIONS.md`,
A11). Under full-support naming two merges sharing a patch make `traceOK` false whether or not they
commute, so a `LayeredPPM` built on `ppmCompat` alone generally emits a trace the VM refuses; §7's
scheduler pairs on site-disjointness, which implies compatibility (`ppmCompat_of_sitesDisjoint`).
-/

namespace FormalRV.System.PPMBridge

open FormalRV.PPM.Prog
open FormalRV.PauliRotation
open FormalRV.QEC.Semantics.Sched
open FormalRV.QEC.Semantics.NoPair
open FormalRV.QEC.LogicalLayout
open FormalRV.System.VM

/-! ## §1. commF-ANTICOMMUTING PRODUCTS CANNOT HAVE DISJOINT SUPPORT.

This is the whole bridge.  The VM sees *sites*; `ppmCompat` sees *axes*.  The only thing relating
them is that an anticommuting overlap is, by definition, an overlap.

"Anticommuting" here means `commF P Q = false`, the repo's GF(2) test.  Tying that to matrix
anticommutation needs the `sortedStrict` hypotheses of `PauliRotation.Semantics.CommBridge`, which
this file neither states nor imports.  The bridge direction used below — `commF = false ⇒ a shared
wire` — is exact as a statement about `commF` and is what everything downstream rests on. -/

/-- **DISJOINT SUPPORT ⇒ `commF` SAYS COMMUTE.**  Not an instance — this binds both products.
`acCount` counts positions of `P` whose wire also occurs in `Q` with a different kind; if no wire of
`P` occurs in `Q` at all, `find?` returns `none` at every position and the count is `0`. -/
theorem commF_of_disjoint_support {P Q : PauliProduct}
    (h : ∀ f ∈ P, ∀ g ∈ Q, f.qubit ≠ g.qubit) : commF P Q = true := by
  have h0 : acCount P Q = 0 := by
    rw [acCount, List.countP_eq_zero]
    intro f hf
    have hnone : Q.find? (fun g => g.qubit == f.qubit) = none := by
      rw [List.find?_eq_none]
      intro g hg hq
      have hgf : g.qubit = f.qubit := by simpa using hq
      exact (h f hf g hg) hgf.symm
    simp [overlapMismatch, hnone]
  simp [commF, h0]

/-- **THE CONTRAPOSITIVE — THE FORM THE BRIDGE USES.**  Stated over the EXISTING
`Labeling.productQubits` rather than a local copy. -/
theorem shares_wire_of_not_commF {P Q : PauliProduct} (h : commF P Q = false) :
    ∃ w, w ∈ productQubits P ∧ w ∈ productQubits Q := by
  by_contra hc
  push_neg at hc
  have hdisj : ∀ f ∈ P, ∀ g ∈ Q, f.qubit ≠ g.qubit := by
    intro f hf g hg heq
    exact hc f.qubit (List.mem_map_of_mem hf) (heq ▸ List.mem_map_of_mem hg)
  rw [commF_of_disjoint_support hdisj] at h
  exact Bool.noConfusion h

/-! ## §2. FROM A STATEMENT TO AN OCCUPANCY — REUSING THE EXISTING SITE FUNCTION.

**NO SITE FUNCTION IS DEFINED HERE.**  `Labeling.stmtQubits` already covers every `PPMStmt`
constructor, including the two this file's first draft got wrong (`.useT q => [q]`,
`.useCCZ a b c => [a,b,c]`).  Redefining it is how the empty-occupancy hole got in. -/

/-- A statement as the VM sees it: its full site list, held for `dur` rounds from `start`.

**`dedup` IS LOAD-BEARING, NOT TIDINESS.**  `stmtQubits` APPENDS the branch supports of a
`measureSel`/`measureSel2`, so a statement measuring `Z₀Z₁` or `X₀X₁` yields `[0,1,0,1]`.  The VM
refuses that outright — measured: `AliasedSites: measure at cycle 0 names [0, 0, 1, 1] — a site
appears twice, so two of its operands are the same physical wire`.  Deduplicating changes no
membership (`List.mem_dedup`), so every theorem below is unaffected. -/
def occOf (start dur : Nat) (s : PPMStmt) : Occ := ⟨(stmtQubits s).dedup, start, dur⟩

/-- A **PROXY** for `cczOps`-style under-naming: keep only the first site.  It is not `cczOps`
and nothing here claims it is. -/
def oneSiteNaming (start dur : Nat) (s : PPMStmt) : Occ :=
  ⟨((stmtQubits s).dedup).take 1, start, dur⟩

/-- The emitted site list never names a wire twice, so `AliasedSites` cannot fire on it. -/
theorem occOf_sites_nodup (start dur : Nat) (s : PPMStmt) : (occOf start dur s).qubits.Nodup :=
  List.nodup_dedup _

/-- Every axis `ppmCompat` inspects has its support inside the statement's site list.  This is the
compatibility of the two existing functions — `stmtAxes` (what is measured) and `stmtQubits` (what
is held) — and it is what lets §3 move from one to the other. -/
theorem mem_stmtQubits_of_mem_axis {s : PPMStmt} {P : PauliProduct} (hP : P ∈ stmtAxes s)
    {w : Nat} (hw : w ∈ productQubits P) : w ∈ stmtQubits s := by
  cases s
  case measure dst P' =>
    simp only [stmtAxes, List.mem_cons, List.not_mem_nil, or_false] at hP
    subst hP; simpa [stmtQubits] using hw
  case measureSel sel dst Pt Pe =>
    simp only [stmtAxes, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> simp [stmtQubits, List.mem_append, hw]
  case measureSel2 s1 s2 dst P00 P01 P10 P11 =>
    simp only [stmtAxes, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> simp [stmtQubits, List.mem_append, hw]
  all_goals simp [stmtAxes] at hP

/-! ## §3. THE TRANSFER: THE VM REFUSES WHAT `ppmCompat` REFUSES — AT ANY WIDTH. -/

/-- `ppmCompat` is an `all`/`all`, so a `false` verdict yields an actual anticommuting pair. -/
theorem exists_anticommuting_axes {s t : PPMStmt} (h : ppmCompat s t = false) :
    ∃ P ∈ stmtAxes s, ∃ Q ∈ stmtAxes t, commF P Q = false := by
  by_contra hc
  push_neg at hc
  have : ppmCompat s t = true := by
    simp only [ppmCompat, List.all_eq_true]
    intro P hP Q hQ
    simpa using hc P hP Q hQ
  rw [this] at h
  exact Bool.noConfusion h

/-- **INCOMPATIBLE STATEMENTS NAME A COMMON SITE.** -/
theorem incompatible_sites_meet {s t : PPMStmt} (h : ppmCompat s t = false) :
    ∃ w, w ∈ stmtQubits s ∧ w ∈ stmtQubits t := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := exists_anticommuting_axes h
  obtain ⟨w, hwP, hwQ⟩ := shares_wire_of_not_commF hPQ
  exact ⟨w, mem_stmtQubits_of_mem_axis hP hwP, mem_stmtQubits_of_mem_axis hQ hwQ⟩

/-- So the VM's `shareQubit` fires on them. -/
theorem incompatible_shareQubit {s t : PPMStmt} (h : ppmCompat s t = false) (start dur : Nat) :
    shareQubit (occOf start dur s) (occOf start dur t) = true := by
  obtain ⟨w, hs, ht⟩ := incompatible_sites_meet h
  simp only [shareQubit, occOf, List.any_eq_true]
  exact ⟨w, List.mem_dedup.2 hs, by simpa using List.mem_dedup.2 ht⟩

/-- Two occupancies in one layer overlap in time, provided a merge takes time at all.
Trivial — the conclusion cannot depend on the statements, only on `0 < dur`.  It is named because
`Occ.OK` is exactly the cheat (`dur = 0`) that would otherwise hide every conflict. -/
theorem same_layer_timeOverlap (start dur : Nat) (hd : 0 < dur) (s t : PPMStmt) :
    timeOverlap (occOf start dur s) (occOf start dur t) = true := by
  simp [timeOverlap, occOf, hd]

/-- A pair `ppmCompat` rejects is a `System.VM.conflict`.

The verdict lands on `System.VM` — an AUDITED root (`scripts/checks/check_system_ledger.py`) — not on a
reconstruction of it.  BUT `System.VM` IS THE LEAN MODEL OF THE VM, NOT `ftq_vm/backend/`.  Those
are two implementations across a language boundary, the same boundary C2 seam 2 records for the
duration model.  Nothing here proves they agree; what exists is agreement MEASURED on §5's
instances, pinned on both Python engines in `ftq_vm/backend/tests/test_parametric_faults.py`. -/
theorem vm_conflict_of_incompatible {s t : PPMStmt} (h : ppmCompat s t = false)
    (start dur : Nat) (hd : 0 < dur) :
    conflict (occOf start dur s) (occOf start dur t) = true := by
  simp [conflict, same_layer_timeOverlap start dur hd s t, incompatible_shareQubit h start dur]

/-- If `o` conflicts with any member of `ts`, `conflictsAny` says so. -/
theorem conflictsAny_of_mem {o x : Occ} {ts : Trace} (hx : x ∈ ts) (h : conflict o x = true) :
    conflictsAny o ts = true := by
  induction ts with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.1 hx with rfl | hy
      · simp [conflictsAny, h]
      · simp [conflictsAny, ih hy]

/-- **THE HEADLINE, AT ANY WIDTH.**  A co-scheduled layer `s :: rest` in which `s` is
`ppmCompat`-incompatible with SOME member of `rest` emits a trace the VM refuses.

What this is: no false accepts **relative to `ppmCompat`**.  It is not "no false accepts" — see
the module docstring's scope note. -/
theorem layer_refused_of_incompatible_pair {s t : PPMStmt} {rest : List PPMStmt}
    (ht : t ∈ rest) (h : ppmCompat s t = false) (start dur : Nat) (hd : 0 < dur) :
    traceOK (occOf start dur s :: rest.map (occOf start dur)) = false := by
  have hc : conflictsAny (occOf start dur s) (rest.map (occOf start dur)) = true :=
    conflictsAny_of_mem (List.mem_map_of_mem ht) (vm_conflict_of_incompatible h start dur hd)
  simp [traceOK, hc]

/-- The width-2 case, as an immediate corollary. -/
theorem vm_refuses_what_ppmCompat_refuses {s t : PPMStmt} (h : ppmCompat s t = false)
    (start dur : Nat) (hd : 0 < dur) :
    traceOK [occOf start dur s, occOf start dur t] = false :=
  layer_refused_of_incompatible_pair (List.mem_singleton_self t) h start dur hd

/-! ## §4. THE BRIDGE OBJECT — THE OBLIGATION IS A FIELD.

A spec must carry its object.  `hlayer` is a FIELD, so a `LayeredPPM` cannot be built without the
commutation proof; there is no back door in which the obligation is "discharged later".  The VM will
never re-check it (§5), so nothing downstream can recover it if it is dropped here. -/

/-- **A PARALLEL-PPM SCHEDULE CARRYING ITS COMMUTATION OBLIGATION.**
It carries the obligation; it does not price anything. -/
structure LayeredPPM where
  /-- The statements, in program order. -/
  prog : List PPMStmt
  /-- Their assignment to surgery layers. -/
  layers : List (List PPMStmt)
  /-- Merges per layer. -/
  width : Nat
  /-- Rounds one merge holds its patches — `τ_s`, the gadget's constant, not the distance
  (`SYSTEM_MODEL_ASSUMPTIONS.md` A10: 14 at `d_p = 20` on `cainxu-lp-d20`). -/
  rounds : Nat
  /-- **THE OBLIGATION, AS A FIELD.**  Not a hypothesis, not a side condition. -/
  hlayer : layeringOK ppmCompat width prog layers = true
  /-- A merge takes time.  `Occ.OK`. -/
  hrounds : 0 < rounds

/-- Layer `i` is emitted at `i · rounds`, every merge in it starting together. -/
def LayeredPPM.trace (B : LayeredPPM) : Trace :=
  (B.layers.zipIdx).flatMap (fun (L, i) => L.map (occOf (i * B.rounds) B.rounds))

/-- Every occupancy the bridge emits takes time — the cheat `Occ.OK` exists to block.
Holds vacuously on the empty program, which also inhabits `LayeredPPM`; see §6. -/
theorem LayeredPPM.trace_durations_positive (B : LayeredPPM) :
    B.trace.all (fun o => decide (0 < o.dur)) = true := by
  simp only [LayeredPPM.trace, List.all_eq_true, List.mem_flatMap]
  rintro o ⟨⟨L, i⟩, -, hmem⟩
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hmem
  simpa [occOf] using B.hrounds

/-! ## §5. THE NEGATIVE RESULT — AND IT IS GENERAL, NOT ONE PAIR. -/

/-- **THE GENERAL FACT: A MEASUREMENT'S OCCUPANCY IS A FUNCTION OF ITS WIRE LIST ALONE.**
Equal wire lists ⇒ equal occupancy, for ANY kinds and ANY outcome slots.  This is the audit boundary
as a theorem rather than as an instance: the Pauli data has nowhere in `Occ` to go. -/
theorem measure_occ_depends_only_on_qubits (start dur : Nat) (d₁ d₂ : CVar) {P Q : PauliProduct}
    (h : productQubits P = productQubits Q) :
    occOf start dur (.measure d₁ P) = occOf start dur (.measure d₂ Q) := by
  simp [occOf, stmtQubits, h]

/-- `Z₀Z₄` — the first merge of both layers. -/
def mA : PPMStmt := .measure 0 [⟨0, .z⟩, ⟨4, .z⟩]

/-- `Z₂Z₄` — commutes with `mA` (same kind on the shared wire 4). -/
def mGood : PPMStmt := .measure 1 [⟨2, .z⟩, ⟨4, .z⟩]

/-- `X₂X₄` — ANTICOMMUTES with `mA` (one mismatched wire). -/
def mBad : PPMStmt := .measure 1 [⟨2, .x⟩, ⟨4, .x⟩]

/-- The Lean checker separates them. -/
theorem ppmCompat_separates_good_from_bad :
    ppmCompat mA mGood = true ∧ ppmCompat mA mBad = false := by
  constructor <;> decide

/-- **AND THE VM CANNOT: THE SOUND AND THE UNSOUND LAYER ARE THE SAME `Trace`** —
by the general theorem above, not by a coincidence of this pair. -/
theorem good_and_bad_emit_the_same_trace (start dur : Nat) :
    [occOf start dur mA, occOf start dur mGood] = [occOf start dur mA, occOf start dur mBad] := by
  have h : occOf start dur mGood = occOf start dur mBad :=
    measure_occ_depends_only_on_qubits start dur 1 1 (by rfl)
  rw [h]

/-- **FULL-SUPPORT NAMING REFUSES THE UNSOUND LAYER** — the conservative direction. -/
theorem fullnamed_anticommuting_pair_refused :
    traceOK [occOf 0 14 mA, occOf 0 14 mBad] = false :=
  vm_refuses_what_ppmCompat_refuses ppmCompat_separates_good_from_bad.2 0 14 (by norm_num)

/-- **AND IT REFUSES THE SOUND ONE IDENTICALLY** — it is the same trace.  So the rule is a
*conservative* proxy for commutation and provably not a faithful one. -/
theorem commuting_pair_also_refused :
    traceOK [occOf 0 14 mA, occOf 0 14 mGood] = false := by decide

/-- **THERE EXISTS AN ANTICOMMUTING CO-SCHEDULED PAIR THE ONE-SITE NAMING ADMITS.**
Stated as existence, which is what is proved: `take 1` keeps the FIRST site, so a pair whose shared
wire happens to come first is still named and still refused.  Here the shared wire is 4, last in
both products, so it is dropped and ownership cannot fire.  "Admits", not "prices" — nothing in
this module computes a cost. -/
theorem onesite_admits_an_anticommuting_pair :
    ppmCompat mA mBad = false
    ∧ traceOK [oneSiteNaming 0 14 mA, oneSiteNaming 0 14 mBad] = true := by
  refine ⟨ppmCompat_separates_good_from_bad.2, by decide⟩

/-- **THE ATTRIBUTABLE NEGATIVE CONTROL.**  Start and duration held FIXED, only the sites
varied: disjoint merges are accepted.  So §5's refusals are attributable to the shared patch and not
to a checker that refuses every width-2 layer. -/
theorem disjoint_pair_accepted :
    traceOK [occOf 0 14 (.measure 0 [⟨0, .z⟩, ⟨1, .z⟩]),
             occOf 0 14 (.measure 1 [⟨2, .z⟩, ⟨3, .z⟩])] = true := by decide

/-- ...and those two are `ppmCompat`-compatible, which is why. -/
theorem disjoint_pair_compatible :
    ppmCompat (.measure 0 [⟨0, .z⟩, ⟨1, .z⟩]) (.measure 1 [⟨2, .z⟩, ⟨3, .z⟩]) = true := by decide

/-- **THE SITE FUNCTION, NOT `ppmCompat`, IS WHAT REFUSES A DOUBLE MAGIC INJECTION.**
`stmtAxes` is empty off the measurement constructors, so `ppmCompat` ACCEPTS two `.useCCZ` on the
same three qubits.  Ownership refuses them only because `Labeling.stmtQubits` names those qubits.
This is the pair that fails if a site function returns `[]` there — as this file's first draft did. -/
theorem useCCZ_pair_accepted_by_ppmCompat_refused_by_ownership :
    ppmCompat (.useCCZ 0 1 2) (.useCCZ 0 1 2) = true
    ∧ traceOK [occOf 0 14 (.useCCZ 0 1 2), occOf 0 14 (.useCCZ 0 1 2)] = false := by
  constructor <;> decide

/-! ## §6. NON-VACUITY, AND ITS LIMITS.

An obligation carried as a field is worthless if no value of the structure exists — that is how a
`Realization` inhabited only by the identity happens.

AND INHABITATION IS NOT THE SAME AS THE FIELD CONSTRAINING ANYTHING.  Two caveats, both real:
* `LayeredPPM` is also inhabited by the EMPTY program (`prog := []`, `layers := []`, `width := 0`),
  on which `trace_durations_positive` holds vacuously.
* The witness below is a SERIAL layering.  Singleton layers have no pair to check, so `hlayer` is
  easy to satisfy there.  (`LayerSchedule.serial_layering_always_ok` is a single closed `decide`
  instance on a four-element `Nat` program, NOT a ∀-statement — do not cite it as one.)

What makes the field bite is proved elsewhere and must be quoted with it:
`PPMLayerCompat.tele_pair_not_layerable` shows `ppmCompat` REFUSES to widen exactly this pair into
one layer, and §5 shows it refuses others.  Inhabitation here, discrimination there. -/

/-- The teleport block's two measurements, serialised — one merge per layer. -/
def serialTeleport : LayeredPPM where
  prog := [teleFst 0 2 sampleAxis, teleSnd 0 2]
  layers := [[teleFst 0 2 sampleAxis], [teleSnd 0 2]]
  width := 2
  rounds := 14
  hlayer := tele_pair_serialises 0 2 sampleAxis
  hrounds := by norm_num

/-- Its trace is the serial one: two merges, 14 rounds apart. -/
theorem serialTeleport_trace :
    serialTeleport.trace
      = [occOf 0 14 (teleFst 0 2 sampleAxis), occOf 14 14 (teleSnd 0 2)] := by decide

/-- The VM admits it.  **THIS CARRIES NO ATTRIBUTION** — every all-singleton `LayeredPPM` is
admitted, because layer `i` occupies `[i·rounds, (i+1)·rounds)` and the intervals never meet,
whatever `ppmCompat` says.  It shows only that the VM does not refuse everything; the attributable
control is `disjoint_pair_accepted`, which varies the sites alone. -/
theorem serialTeleport_admitted : traceOK serialTeleport.trace = true := by decide

/-! ## §7. THE POSITIVE DIRECTION — WHAT THE VM *DOES* CERTIFY.

§3 is one-directional: the VM refuses what `ppmCompat` refuses.  That is the safe half, and on its
own it licenses nothing — a checker that refused everything would satisfy it.  §5's positive
instances are closed `decide`s on one pair.

This section supplies the ∀-statement, and with it the resolution of the audit boundary **for
schedules built this way**.  The boundary of §5 is permanent: given an arbitrary layer, the VM cannot
check commutation, because commutation is not in the IR.  But a scheduler is not obliged to hand the
VM an arbitrary layer.  If it pairs only on **site-disjointness**, then:

> `ppmCompat_of_sitesDisjoint` — **site-disjointness SUBSUMES commutation.**

so the property the VM *can* check implies the property it cannot.  This does not repair §5 and
must not be quoted as doing so.  It changes what the *emitter* is allowed to do, not what the VM can
see: `good_and_bad_emit_the_same_trace` is still true of the two layers there, and a schedule built
by any other means is still unaudited.  What it buys is that `System/PPMListing`'s scheduler emits
only layers whose soundness the VM's own ownership check already entails.

It is also strictly weaker as a *scheduling* criterion — `commuting_pair_also_refused` exhibits a
commuting pair that shares a patch, so this discipline gives up real parallelism.  Measured on
`groundPPM 2 3 2 2`: 72% of adjacent pairs commute, 44% are site-disjoint.  The 28-point gap is what
this trade costs, and it is why the achieved speedup is 1.53× and not 2×. -/

/-- Two statements name no common site.  Stated over `stmtQubits` directly — `dedup` changes no
membership, so this is equivalent to the disjointness of the emitted `Occ.qubits`. -/
def sitesDisjoint (s t : PPMStmt) : Bool :=
  (stmtQubits s).all (fun q => !((stmtQubits t).contains q))

theorem sitesDisjoint_mem {s t : PPMStmt} (h : sitesDisjoint s t = true) {w : Nat}
    (hs : w ∈ stmtQubits s) (ht : w ∈ stmtQubits t) : False := by
  rw [sitesDisjoint, List.all_eq_true] at h
  have := h w hs
  simp [ht] at this

/-- **SITE-DISJOINTNESS SUBSUMES COMMUTATION.**

This was MEASURED before it was proved: over the 4 997 adjacent pairs of `groundPPM 2 3 2 2`,
`adjBoth = adjDisjoint` exactly — every site-disjoint pair already passed `ppmCompat`, at two
independent parameter points.  A coincidence that exact is a theorem, and it is this one: it is the
contrapositive of `incompatible_sites_meet`, i.e. of `commF_of_disjoint_support`.

The consequence for cost is the whole story of the parallel schedule: **patch contention, not
anticommutation, is the binding constraint.** -/
theorem ppmCompat_of_sitesDisjoint {s t : PPMStmt} (h : sitesDisjoint s t = true) :
    ppmCompat s t = true := by
  by_contra hc
  have hf : ppmCompat s t = false := by simpa using hc
  obtain ⟨w, hws, hwt⟩ := incompatible_sites_meet hf
  exact sitesDisjoint_mem h hws hwt

/-- Disjoint sites ⇒ the VM's ownership predicate does not fire, at ANY two start times. -/
theorem not_shareQubit_of_sitesDisjoint {s t : PPMStmt} (h : sitesDisjoint s t = true)
    (a b c d : Nat) : shareQubit (occOf a b s) (occOf c d t) = false := by
  by_contra hcon
  have hx : shareQubit (occOf a b s) (occOf c d t) = true := by simpa using hcon
  simp only [shareQubit, occOf, List.any_eq_true] at hx
  obtain ⟨q, hq, hq2⟩ := hx
  exact sitesDisjoint_mem h (List.mem_dedup.1 hq)
    (List.mem_dedup.1 (by simpa [List.contains_iff_mem] using hq2))

theorem no_conflict_of_sitesDisjoint {s t : PPMStmt} (h : sitesDisjoint s t = true)
    (a b c d : Nat) : conflict (occOf a b s) (occOf c d t) = false := by
  simp [conflict, not_shareQubit_of_sitesDisjoint h]

/-- The dual of `conflictsAny_of_mem`: nothing to conflict with means no conflict. -/
theorem conflictsAny_eq_false {o : Occ} : ∀ {ts : Trace}, (∀ x ∈ ts, conflict o x = false) →
    conflictsAny o ts = false
  | [], _ => rfl
  | y :: ys, h => by
      have hy : conflict o y = false := h y List.mem_cons_self
      have hrest : conflictsAny o ys = false :=
        conflictsAny_eq_false (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp [conflictsAny, hy, hrest]

/-- **A PAIRWISE SITE-DISJOINT LAYER IS ADMITTED — AT ANY WIDTH.**

The counterpart of `layer_refused_of_incompatible_pair`, and the reason a scheduler can now emit a
schedule the VM accepts by construction rather than by trial.

`List.Pairwise` is POSITIONAL, which is what makes this sound on a layer that repeats a statement:
`[x, x]` would require `sitesDisjoint x x = true`, false for any `x` with a nonempty support.  A
membership-quantified hypothesis guarded by `s ≠ t` would have admitted the duplicate layer that
`layeringOK`'s `Nodup` clause exists to refuse. -/
theorem layer_admitted_of_pairwise (start dur : Nat) : ∀ {L : List PPMStmt},
    L.Pairwise (fun s t => sitesDisjoint s t = true) → traceOK (L.map (occOf start dur)) = true
  | [], _ => rfl
  | s :: rest, h => by
      obtain ⟨hd, ht⟩ := List.pairwise_cons.1 h
      have hno : conflictsAny (occOf start dur s) (rest.map (occOf start dur)) = false := by
        refine conflictsAny_eq_false ?_
        intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        exact no_conflict_of_sitesDisjoint (hd u hu) _ _ _ _
      simp [List.map_cons, traceOK, hno, layer_admitted_of_pairwise start dur ht]

/-- The width-2 case the scheduler actually emits. -/
theorem pair_layer_admitted {s t : PPMStmt} (h : sitesDisjoint s t = true) (start dur : Nat) :
    traceOK [occOf start dur s, occOf start dur t] = true :=
  layer_admitted_of_pairwise start dur (L := [s, t]) (by simp [h])

/-- **AND THE TRADE IS REAL, NOT NOTIONAL.**  `mA` and `mGood` COMMUTE — `ppmCompat` accepts
them — and this scheduler still refuses to pair them, because they share patch 4.  So the discipline
gives up parallelism the Pauli algebra would allow.  Pinned as a discriminating pair so the cost of
§7's soundness argument cannot be quietly forgotten. -/
theorem sitesDisjoint_is_strictly_stronger :
    ppmCompat mA mGood = true ∧ sitesDisjoint mA mGood = false := by
  refine ⟨ppmCompat_separates_good_from_bad.1, by decide⟩

/-! ## §8. THE GATE. -/

#verify_clean commF_of_disjoint_support
#verify_clean shares_wire_of_not_commF
#verify_clean mem_stmtQubits_of_mem_axis
#verify_clean exists_anticommuting_axes
#verify_clean incompatible_sites_meet
#verify_clean occOf_sites_nodup
#verify_clean incompatible_shareQubit
#verify_clean same_layer_timeOverlap
#verify_clean vm_conflict_of_incompatible
#verify_clean conflictsAny_of_mem
#verify_clean layer_refused_of_incompatible_pair
#verify_clean vm_refuses_what_ppmCompat_refuses
#verify_clean LayeredPPM.trace_durations_positive
#verify_clean measure_occ_depends_only_on_qubits
#verify_clean ppmCompat_separates_good_from_bad
#verify_clean good_and_bad_emit_the_same_trace
#verify_clean fullnamed_anticommuting_pair_refused
#verify_clean commuting_pair_also_refused
#verify_clean onesite_admits_an_anticommuting_pair
#verify_clean disjoint_pair_accepted
#verify_clean disjoint_pair_compatible
#verify_clean useCCZ_pair_accepted_by_ppmCompat_refused_by_ownership
#verify_clean serialTeleport_trace
#verify_clean serialTeleport_admitted
#verify_clean sitesDisjoint_mem
#verify_clean ppmCompat_of_sitesDisjoint
#verify_clean not_shareQubit_of_sitesDisjoint
#verify_clean no_conflict_of_sitesDisjoint
#verify_clean conflictsAny_eq_false
#verify_clean layer_admitted_of_pairwise
#verify_clean pair_layer_admitted
#verify_clean sitesDisjoint_is_strictly_stronger

end FormalRV.System.PPMBridge
