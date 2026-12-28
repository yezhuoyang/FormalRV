import FormalRV.Framework.ResourceEstimate

/-!
# Pluggable cost models with purpose-tagged ancilla

This module defines `CostModel`, a named bundle of rules that produces the architecture numbers of the
general resource estimate from a code, with the purpose-tagged ancilla budget `AncillaBudget` whose
`AncillaBudget.total` is what the system provisions. `estimateWith` composes a model with the estimate,
and `estimateWith_time`, `estimateWith_qubits` and `estimateWith_eq_estimate` hold for every model by
`rfl`. Two instances follow, `surfaceModel` and `qldpcModel`, with their contrast machine-checked: the
surface code bundles its operation ancilla into a standing patch of twice the size, so its surgery
ancilla is zero (`surface_surgery_zero`), while qLDPC surgery ancilla does not depend on the code
(`qldpc_surgery_area_independent`).

Code- or hardware-specific cost rules are instances of `CostModel`, not special cases outside it, so
switching between surface code and qLDPC is a parameter change. The purpose tags are a verification aid,
not a system-level distinction: they let an audit check the allocation for each purpose and make the
physical QEC and surgery compilation allocate ancilla for each. There are two purposes: `syndrome`
(check ancilla, about one per parity check) and `surgery` (the operation zone; measuring a logical Pauli
product is lattice surgery, so it shares this budget). Routing is not a tag: on a reconfigurable
neutral-atom array it is atom transport, a time cost of the schedule, and the surface code's standing
routing area is a per-logical layout cost carried in `physPer`. qLDPC surgery ancilla scales with the
physical weight of the measured operator (Cross et al. 2024, arXiv:2407.18393).
-/

namespace FormalRV.Framework.Resource

open FormalRV.Framework

/-! ## (1) Purpose-tagged ancilla budget

    At the system level these are all just ancilla qubits from the one
    `RequestFreshAncilla` syscall (it provisions `.total`).  The tags are a
    verification aid: they let an audit check each purpose's rule independently,
    and they force the physical QEC / surgery compilation to remember to allocate
    ancilla for each purpose. -/

/-- Ancilla qubits broken down by purpose, for verification.  `total` is the flat
    count the system actually requests (purpose-agnostic); the two tags attribute
    it so the compiler's allocation can be checked per purpose and no purpose is
    forgotten. -/
structure AncillaBudget where
  /-- syndrome-extraction (check) ancilla — the always-on QEC cost
      (≈ one per stabilizer parity check). -/
  syndrome : Nat
  /-- lattice-surgery ancilla (the operation-zone N_A).  "Measuring a logical
      Pauli" is lattice surgery, so it shares this — not a separate purpose. -/
  surgery  : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The total ancilla the system requests = sum over purposes.  This is what the
    purpose-agnostic `RequestFreshAncilla` syscall provisions. -/
def AncillaBudget.total (a : AncillaBudget) : Nat :=
  a.syndrome + a.surgery

/-! ## (2) The pluggable cost model

    Mirrors `SpaceTimeInvariant`: a named bundle of computable rules.  Instances
    are *values*; the composition theorem is proven once over `∀ m`.  No
    `deriving` (the fields are functions — no `DecidableEq`/`Repr`); we never
    compare models, we quantify over them. -/

/-- A resource cost model: the pluggable rules that turn a code (+ workload +
    measured-operator weight + parallel-PPM count) into the architecture numbers
    the general `estimate` consumes.

    `ancilla c w op_weight parallel : AncillaBudget` is the purpose-tagged rule
    that differs between code families.  `op_weight` is the measured logical
    operator's physical Hamming weight `w` (in the repo, `rowWeight (L.selectZ S)`);
    `parallel` is the number of PPMs run simultaneously; `w : Workload` supplies
    `n_logical` where a rule needs it.  (Surface's per-logical routing area lives
    in `physPer`, not here — see the module docstring.) -/
structure CostModel where
  /-- Human-readable tag (mirrors `SpaceTimeInvariant.name`). -/
  name    : String
  /-- code-cycles to execute one logical Toffoli, from the code. -/
  tauToff : QECCode → Nat
  /-- physical qubits per logical qubit, from the code (for surface this includes
      the standing routing area — a per-logical layout cost). -/
  physPer : QECCode → Nat
  /-- purpose-tagged operation-ancilla footprint:
      `code → workload → op_weight → parallel → AncillaBudget`. -/
  ancilla : QECCode → Workload → Nat → Nat → AncillaBudget
  /-- magic-state factory footprint, from the code. -/
  factory : QECCode → Nat

/-- Build the existing `Architecture` record from a model + workload + code + the
    measured operator's weight + the parallel-PPM count.  The flat
    `ancilla_qubits` field — what the purpose-agnostic syscall sees — receives the
    budget's `total`; everything downstream is reused unchanged. -/
def CostModel.toArch (m : CostModel) (w : Workload) (c : QECCode)
    (op_weight parallel : Nat) : Architecture :=
  { tau_toff_cycles  := m.tauToff c
    phys_per_logical := m.physPer c
    ancilla_qubits   := (m.ancilla c w op_weight parallel).total
    factory_qubits   := m.factory c }

/-- System-level view: the architecture's flat `ancilla_qubits` (what
    `RequestFreshAncilla` provisions) is exactly the budget `total` — the
    purpose tags do not change the system interface; they are a verification aid. -/
theorem toArch_ancilla_total (m : CostModel) (w : Workload) (c : QECCode)
    (op_weight parallel : Nat) :
    (m.toArch w c op_weight parallel).ancilla_qubits
      = (m.ancilla c w op_weight parallel).total := rfl

/-- The entry point: estimate resources under a plugged-in cost model. -/
def estimateWith (m : CostModel) (hw : Hardware) (w : Workload) (c : QECCode)
    (op_weight parallel : Nat) : ResourceEstimate :=
  estimate hw w (m.toArch w c op_weight parallel)

/-! ## (3) The general composition theorem — proven once, `∀ model`, by `rfl`. -/

/-- For every cost model, the wallclock is the explicit composition of the
    model's own `tauToff` rule with the workload and hardware. -/
theorem estimateWith_time (m : CostModel) (hw : Hardware) (w : Workload)
    (c : QECCode) (op_weight parallel : Nat) :
    (estimateWith m hw w c op_weight parallel).time_us_tenths
      = w.n_toff * m.tauToff c * hw.cycle_time_us_tenths := rfl

/-- For every cost model, the physical-qubit count is the explicit composition
    of `physPer` / the ancilla budget `total` / `factory`. -/
theorem estimateWith_qubits (m : CostModel) (hw : Hardware) (w : Workload)
    (c : QECCode) (op_weight parallel : Nat) :
    (estimateWith m hw w c op_weight parallel).qubits
      = w.n_logical * m.physPer c
        + (m.ancilla c w op_weight parallel).total
        + m.factory c := rfl

/-- The same count, with the ancilla expanded by purpose — the audit view:
    data + syndrome + surgery + factory. -/
theorem estimateWith_qubits_tagged (m : CostModel) (hw : Hardware) (w : Workload)
    (c : QECCode) (op_weight parallel : Nat) :
    (estimateWith m hw w c op_weight parallel).qubits
      = w.n_logical * m.physPer c
        + (m.ancilla c w op_weight parallel).syndrome
        + (m.ancilla c w op_weight parallel).surgery
        + m.factory c := by
  rw [estimateWith_qubits]; simp only [AncillaBudget.total]; omega

/-- Monotonicity carries over for free: `estimateWith m …` is *definitionally* an
    `estimate` call, so the sensitivity lemmas (`time_mono_*`, `qubits_mono_*`)
    apply to every plugged-in model without re-proof. -/
theorem estimateWith_eq_estimate (m : CostModel) (hw : Hardware) (w : Workload)
    (c : QECCode) (op_weight parallel : Nat) :
    estimateWith m hw w c op_weight parallel
      = estimate hw w (m.toArch w c op_weight parallel) := rfl

/-! ## (4) Instance: surface code — operation-ancilla bundled into a standing
    ~2× patch (area-scaling, weight-independent).

    `physPer = 2 · physPerLogical`: the per-logical patch (which already bundles
    the in-patch syndrome-measure qubits) plus an equal-area standing routing
    region — a per-logical layout cost (gidney-ekera-2021 §2.14 + Fig. 8: 2(d+1)²
    per logical; Litinski 2019: ~1.5–2×).  The operation-ancilla tags are both 0:
    surface syndrome is in-patch, and surgery merges happen in the already-
    allocated routing area.  So the audit-relevant ancilla is the standing
    footprint, not a transient per-operation cost. -/
def surfaceModel (factory : Nat) : CostModel :=
  { name    := "surface-code lattice surgery (standing ~2x patch, area-scaling)"
    tauToff := fun c => c.d
    physPer := fun c => 2 * physPerLogical c
    ancilla := fun _ _ _ _ =>
      { syndrome := 0     -- bundled in the patch (physPer)
        surgery  := 0 }   -- merges happen in the already-allocated routing area
    factory := fun _ => factory }

/-! ## (5) Instance: qLDPC code — surgery scales with operator weight,
    area-independent; syndrome = explicit parity-check count.

    The data block packs `k` logicals into `n` data qubits, so
    `physPer = ⌈n/k⌉`.  Syndrome ancilla = `(n-k)/2` — one basis of stabilizer
    ancilla, consistent with qianxu's per-zone footprint `N = n + (n-k)/2`
    (data + one basis; qianxu Ext. Data Table I, p.13).  Surgery ancilla =
    `parallel · op_weight` (Θ(w) per measured operator, coefficient 1 matching
    `cross_2025_ancilla_per_weight`, summed over parallel PPMs), and it does not
    see the code's area `n`.  Qubit routing is atom transport — a time cost in
    the schedule layer, not an ancilla-qubit tag here.

    Honest residues (documented, not hidden):
    • syndrome extraction schedule.  We charge qianxu's `(n-k)/2` — one basis of
      stabilizer ancilla — because X- and Z-stabilizers are measured sequentially
      (the X/Z ancilla time-multiplexed; "reuse-over-time is a time cost", same
      idea as routing).  A scheme extracting both bases at once would need
      `|hx| + |hz| = n-k` (≈ 2×) — a conservative upper bound, not charged here.
      (qianxu Ext. Data Table I, p.13; App. E.1, p.21.)
    • Θ(w) coefficient assumes good Tanner-graph boundary expansion (β = Θ(1);
      otherwise O(w·log³w), qianxu App. B / Cross §); a cross-block bridge adds a
      subleading `d` qubits. -/
def qldpcModel (factory : Nat) : CostModel :=
  { name    := "qLDPC code surgery (surgery weight-scaling, area-independent)"
    tauToff := fun c => c.d
    physPer := fun c => physPerLogical c
    ancilla := fun c _w op_weight parallel =>
      { syndrome := (c.n - c.k) / 2               -- one basis (qianxu N = n + (n-k)/2)
        surgery  := parallel * op_weight }        -- Θ(w)·parallel  (coeff 1 = cross_2025)
    factory := fun _ => factory }

/-! ## (6) The headline contrast, machine-checked — by purpose. -/

/-- qLDPC surgery ancilla is independent of the code (its data-block size `n`):
    it depends only on the measured operator's weight and the parallel count. -/
theorem qldpc_surgery_area_independent (factory : Nat) (c c' : QECCode)
    (w : Workload) (op_weight parallel : Nat) :
    ((qldpcModel factory).ancilla c w op_weight parallel).surgery
      = ((qldpcModel factory).ancilla c' w op_weight parallel).surgery := rfl

/-- qLDPC surgery ancilla in closed form: `parallel · op_weight`. -/
theorem qldpc_surgery_eq (factory : Nat) (c : QECCode) (w : Workload)
    (op_weight parallel : Nat) :
    ((qldpcModel factory).ancilla c w op_weight parallel).surgery = parallel * op_weight := rfl

/-- qLDPC syndrome ancilla = qianxu's one-basis count `(n-k)/2`, consistent with
    the per-zone footprint `N = n + (n-k)/2`. -/
theorem qldpc_syndrome_eq (factory : Nat) (c : QECCode) (w : Workload)
    (op_weight parallel : Nat) :
    ((qldpcModel factory).ancilla c w op_weight parallel).syndrome
      = (c.n - c.k) / 2 := rfl

/-- Surface footprint scales with data area: per-logical cost is
    `2 · physPerLogical c`, proportional to the patch size — and independent of
    the measured operator's weight (this is where surface routing-area lives). -/
theorem surface_phys_area_scaling (factory : Nat) (c : QECCode) :
    (surfaceModel factory).physPer c = 2 * physPerLogical c := rfl

/-- Surface has no per-operation surgery ancilla (it is 0 — bundled in physPer). -/
theorem surface_surgery_zero (factory : Nat) (c : QECCode) (w : Workload)
    (op_weight parallel : Nat) :
    ((surfaceModel factory).ancilla c w op_weight parallel).surgery = 0 := rfl

/-- Surface has no separate syndrome ancilla tag (it is 0 — bundled in physPer). -/
theorem surface_syndrome_zero (factory : Nat) (c : QECCode) (w : Workload)
    (op_weight parallel : Nat) :
    ((surfaceModel factory).ancilla c w op_weight parallel).syndrome = 0 := rfl

/-! ### Concrete qLDPC surgery ancilla vs qianxu Extended Data Table III (p.18),
    low-rate surgery (`parallel = 1`).  The rule reproduces the Θ(w) surgery
    qubit term (syndrome checks tracked separately in `.syndrome`). -/

/-- Dummy workload (the surgery term ignores it). -/
private def w0 : Workload := { n_toff := 0, n_logical := 0 }

/-- Processor bb18, physical weight 104 ⇒ 104 surgery ancilla qubits
    (Table 189 total = 104 surgery + 85 checks). -/
example : ((qldpcModel 0).ancilla { n := 248, k := 10, d := 18, hx := [], hz := [] } w0 104 1).surgery
    = 104 := by decide

/-- Processor lp_20^{3,5}, physical weight 460 ⇒ 460 surgery ancilla (Table 813 = 460+353). -/
example : ((qldpcModel 0).ancilla { n := 1122, k := 148, d := 20, hx := [], hz := [] } w0 460 1).surgery
    = 460 := by decide

/-- High-rate / parallel: 8 simultaneous weight-104 PPMs ⇒ 8·104 = 832 surgery
    ancilla (the Õ(k·ω) parallel family). -/
example : ((qldpcModel 0).ancilla { n := 248, k := 10, d := 18, hx := [], hz := [] } w0 104 8).surgery
    = 832 := by decide

/-! ### End-to-end smokes: the instances are corollaries of the general theorem. -/

/-- qLDPC end-to-end qubit composition, tagged by purpose (instance of
    `estimateWith_qubits_tagged`): data + syndrome(=(n-k)/2) + Θ(w)·p + factory. -/
example (hw : Hardware) (w : Workload) (c : QECCode) (ow p : Nat) :
    (estimateWith (qldpcModel 2565) hw w c ow p).qubits
      = w.n_logical * physPerLogical c + (c.n - c.k) / 2 + p * ow + 2565 := by
  simp only [estimateWith_qubits_tagged, qldpcModel]

/-- Surface end-to-end qubit composition: data area `2 · physPerLogical c` per
    logical, with both operation-ancilla tags 0 (bundled in the standing patch). -/
example (hw : Hardware) (w : Workload) (c : QECCode) (ow p : Nat) :
    (estimateWith (surfaceModel 2565) hw w c ow p).qubits
      = w.n_logical * (2 * physPerLogical c) + 2565 := by
  simp only [estimateWith_qubits_tagged, surfaceModel, Nat.add_zero]

end FormalRV.Framework.Resource
