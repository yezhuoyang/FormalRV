/-
  FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- GAP-3 discharge, MODULAR PROGRESS: the
  EASY (pure-layout) fields of `PerPrimeAdvanceDataV2` (RealModexpHstepAssemblerV2)
  proved as SEPARATE, REUSABLE named lemmas + a concrete disjoint layout WITNESS,
  and a PRECISE MAP of the remaining SEAM / CLEAN / CRUX fields.

  ## Where this sits

  The modexp value-correctness endpoint carries `hstep` (GAP-3 per-step circuit
  correctness) undischarged.  The reduction is DONE and sound:
  `perPrimeStep_advance_arrow_v2` (RealModexpHstepAssemblerV2.lean:167) turns an
  inhabitant of `PerPrimeAdvanceDataV2 obj ..` into the endpoint's exact `hstep`
  arrow.  So the ENTIRE remaining GAP-3 content = build that inhabitant for the
  REAL circuit `obj := concreteObj` (RealModexpHstepSeamConnect.lean:69).

  This is a LARGE multi-round effort.  THIS module makes MODULAR, CHECKABLE
  progress by proving the bundle's fields as INDIVIDUAL named lemmas.

  ## The 10 EASY fields (pure layout, `omega`) -- CLOSED HERE

  Ten of the bundle's fields are register-disjointness / ordering / band facts of
  the layout bases (`ancBase, addrBase, q_start, qbase, flagPos, trunc, numWin3,
  wM, n`).  They are INDEPENDENT of `obj` -- they never mention `EGate.applyNat`.
  We capture them in a REUSABLE config predicate `ConcreteLayoutV2` (a bundle of
  ordering hypotheses any concrete disjoint stacked layout satisfies) and discharge
  each EASY field from it by `omega`:

    * `field_h_anc_pos`     -- `0 < ancBase`
    * `field_h_anc_addr`    -- ancilla / address-register disjointness
    * `field_h_anc_blk`     -- ancilla outside the accumulator block
    * `field_h_addr_blk`    -- address register outside the accumulator block
    * `field_hqbase`        -- accumulator block below the phaseup shift
    * `field_hsep`          -- loop3 y-register disjoint from the address register
    * `field_hflag_out`     -- flag outside the accumulator band
    * `field_htrunc_pos`    -- `0 < trunc`
    * `field_htrunc_band`   -- `trunc <= 2^(n+1)`
    * `field_hr_lt`         -- `r_pj j < 2^(numWin3*wM)` (residue fits the word)

  and a CONCRETE non-vacuity witness `concreteLayoutV2_witness` (a genuinely disjoint
  stacked instance) shows the config is INHABITED (NON-DEGENERATE).

  ## What is NOT closed here (the honest map, deferred to later rounds)

    * SEAM fields (`hout`, `hclean`, `hdstclean`) -- REUSE
      `seam_provides_perPrimeStep_hout` (RealModexpHstepSeamConnect.lean:93) +
      routed-decode cleanliness.  These are `forall f` facts about
      `EGate.applyNat (concreteObj .. j) f`; the seam supplies `hout` directly, but
      wiring its full hypothesis list (the `hframed` / table-row contracts) into the
      bundle is a per-prime CONFIG assembly, not a layout omega.
    * CLEAN fields (`h_cin/h_flag/h_read` about `perPrimeStep concreteObj .. f`,
      `hbase_ctrl/anc/carry/addend/ladder` about `perPrimeStepReduced concreteObj .. f`)
      -- REUSE `loop4BodyWiredRT_preserves` (RealModexpLoop4.lean:962) +
      `gatedReduceRT_returns_clean` (RealModexpLoop4Coset.lean:2038), threaded through
      the obj;route;body;reduce composite.  Frame reuse, but on the COMPOSITE object.
    * CRUX (`hx_def`, `hwf`) -- `hx_def` is a definition-unfold; `hwf` is THE GAP-3
      HEART (the routed decode of `concreteObj`'s output = the input accumulator's
      mod-trunc reband, i.e. the circuit COMPUTED the CRT coefficient).  See the
      HONEST MAP block at the end for the PRECISE named value lemma `hwf` needs.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepAssemblerV2
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepSeamConnect
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpAssembly
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Shor
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpHstepAssemblerV2
open FormalRV.Audit.Gidney2025.RealModexpHstepSeamConnect

noncomputable section

/-- **★ REUSABLE layout-config bundle for the EASY `PerPrimeAdvanceDataV2` fields.**

    A bundle of the register-disjointness / ordering / band hypotheses that ANY
    concrete disjoint stacked per-prime layout satisfies.  It is `obj`-FREE -- it
    only constrains the abstract layout bases -- so it is REUSABLE across every
    per-prime object.  Each EASY field of `PerPrimeAdvanceDataV2` is discharged
    from this bundle by `omega` (the ten `field_*` lemmas below).

    The concrete stacked layout (shared unary scratch `[0,2w]`, per-prime disjoint
    blocks) inhabits this bundle -- see `concreteLayoutV2_witness`. -/
structure ConcreteLayoutV2
    (addrBase : Nat → Nat) (r_pj : Nat → Nat)
    (numWin3 wM ancBase q_start qbase flagPos trunc n wE : Nat) : Prop where
  /-- QROM ancilla base is positive (above the ctrl wire `0`). -/
  anc_pos : 0 < ancBase
  /-- ancilla region `[ancBase, ancBase + numWin3*wM)` disjoint from EVERY address
      register `[addrBase j, addrBase j + numWin3*wM)`. -/
  anc_addr : ∀ (j i i' : Nat), i < numWin3 * wM → i' < numWin3 * wM →
    ancBase + i ≠ addrBase j + i'
  /-- ancilla region sits ABOVE the accumulator block `[q_start, q_start+2*(n+2)]`. -/
  anc_hi : q_start + 2 * (n + 2) < ancBase
  /-- address registers sit ABOVE the accumulator block. -/
  addr_hi : ∀ (j : Nat), q_start + 2 * (n + 2) < addrBase j
  /-- accumulator block ends at or below the phaseup shift `qbase`. -/
  qbase_ge : q_start + 2 * (n + 2) ≤ qbase
  /-- loop3 y-register `[loop3YBase, +numWin3*wM)` disjoint from every address register. -/
  ysep : ∀ (j a b : Nat), a < numWin3 * wM → b < numWin3 * wM →
    loop3YBase wE wM (numWin3 * wM) + a ≠ addrBase j + b
  /-- each per-prime residue `r_pj j` fits the residue word: `r_pj j < 2^(numWin3*wM)`. -/
  r_fits : ∀ (j : Nat), r_pj j < 2 ^ (numWin3 * wM)
  /-- flag is out of the accumulator band. -/
  flag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos
  /-- truncation modulus positive. -/
  trunc_pos : 0 < trunc
  /-- truncation modulus fits the runway band `2^(n+1)`. -/
  trunc_band : trunc ≤ 2 ^ (n + 1)

variable (obj : Nat → EGate)
variable (addrBase : Nat → Nat)
variable (numWin3 wM ancBase q_start qbase flagPos trunc n wE : Nat)
variable (Tf : Nat → Nat → Nat) (r_pj : Nat → Nat)

/-- EASY field `h_anc_pos` of `PerPrimeAdvanceDataV2` from the layout config. -/
theorem field_h_anc_pos
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    0 < ancBase := L.anc_pos

/-- EASY field `h_anc_addr` (ancilla / address disjointness). -/
theorem field_h_anc_addr
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    ∀ (j i i' : Nat), i < numWin3 * wM → i' < numWin3 * wM →
      ancBase + i ≠ addrBase j + i' := L.anc_addr

/-- EASY field `h_anc_blk` (ancilla outside the accumulator block). -/
theorem field_h_anc_blk
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    ∀ (j i : Nat), i < numWin3 * wM →
      ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * (n + 2)) := by
  intro _j i hi
  have := L.anc_hi
  omega

/-- EASY field `h_addr_blk` (address register outside the accumulator block). -/
theorem field_h_addr_blk
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    ∀ (j i : Nat), i < numWin3 * wM →
      ¬ (q_start ≤ addrBase j + i ∧ addrBase j + i ≤ q_start + 2 * (n + 2)) := by
  intro j i hi
  have := L.addr_hi j
  omega

/-- EASY field `hqbase` (accumulator block below the phaseup shift). -/
theorem field_hqbase
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    q_start + 2 * (n + 2) ≤ qbase := L.qbase_ge

/-- EASY field `hsep` (loop3 y-register disjoint from the address register). -/
theorem field_hsep
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    ∀ (j a b : Nat), a < numWin3 * wM → b < numWin3 * wM →
      loop3YBase wE wM (numWin3 * wM) + a ≠ addrBase j + b := L.ysep

/-- EASY field `hr_lt` (residue fits the word). -/
theorem field_hr_lt
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    ∀ (j : Nat), r_pj j < 2 ^ (numWin3 * wM) := L.r_fits

/-- EASY field `hflag_out` (flag out of the accumulator band). -/
theorem field_hflag_out
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos := L.flag_out

/-- EASY field `htrunc_pos`. -/
theorem field_htrunc_pos
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    0 < trunc := L.trunc_pos

/-- EASY field `htrunc_band`. -/
theorem field_htrunc_band
    (L : ConcreteLayoutV2 addrBase r_pj numWin3 wM ancBase q_start qbase flagPos trunc n wE) :
    trunc ≤ 2 ^ (n + 1) := L.trunc_band

/-- **★ CONCRETE non-vacuity WITNESS of the layout config (NON-DEGENERATE).**

    A genuinely disjoint stacked instance with the shared unary scratch below the
    accumulator, the accumulator block, then the ancilla and per-prime address
    registers ABOVE it, the loop3 y-register disjoint, the flag above the band, and
    the truncation modulus in-band.  Chosen constants:
      `numWin3 = 2, wM = 2` (so `numWin3*wM = 4`), `wE = 2`, `n = 3`
      (accumulator block `[q_start, q_start+10]`), `q_start = 20`,
      `ancBase = 100` (well above block, `+i < 104`), `addrBase j = 200 + 100*j`
      (per-prime disjoint, each `+i < base+4`), `qbase = 40`, `flagPos = 500`,
      `trunc = 8 <= 2^(n+1) = 16`.  `loop3YBase 2 2 4 = 1+2*4+(2*4+1) = 18`,
      window `[18, 22)` disjoint from every `addrBase j >= 200`.  Residues
      `r_pj j = (j % 7) + 1` (NONZERO -- non-degenerate) all `< 8 < 16 = 2^4`.  All by `omega`. -/
theorem concreteLayoutV2_witness :
    ConcreteLayoutV2 (fun j => 200 + 100 * j) (fun j => (j % 7) + 1) 2 2 100 20 40 500 8 3 2 where
  anc_pos := by omega
  anc_addr := by intro j i i' hi hi'; omega
  anc_hi := by omega
  addr_hi := by intro j; omega
  qbase_ge := by omega
  ysep := by
    intro j a b ha hb
    simp only [loop3YBase]
    omega
  r_fits := by
    intro j
    have hj : (j % 7) + 1 < 16 := by have := Nat.mod_lt j (by norm_num : 0 < 7); omega
    have h16 : (16 : Nat) = 2 ^ (2 * 2) := by norm_num
    rw [← h16]; exact hj
  flag_out := by omega
  trunc_pos := by omega
  trunc_band := by norm_num

-- Verification gates on every headline (the 10 EASY field discharges + the witness).
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_h_anc_pos
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_h_anc_addr
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_h_anc_blk
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_h_addr_blk
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_hqbase
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_hsep
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_hr_lt
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_hflag_out
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_htrunc_pos
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.field_htrunc_band
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge.concreteLayoutV2_witness

/-!
## HONEST MAP of the remaining fields (SEAM / CLEAN / CRUX) -- NOT closed here

The 10 EASY (pure-layout) fields above are discharged from `ConcreteLayoutV2` (obj-free,
reusable), with a non-degenerate concrete witness.  The remaining fields of
`PerPrimeAdvanceDataV2` are the `forall f` circuit-execution obligations.  Each is mapped to
the PRECISE existing lemma it must reuse:

### SEAM fields
  * `hout` -- REUSE `seam_provides_perPrimeStep_hout` (RealModexpHstepSeamConnect.lean:93)
    at `obj := concreteObj`.  That lemma ALREADY delivers, per `(j, f)`, the exact
    `ExpModNStepInvFramed .. (EGate.applyNat (concreteObj .. j) f)` the bundle's `hout`
    asks for, from the CLOSED seam.  Residual = supplying its per-prime CONFIG hypothesis
    list (`hframed`, the `hrowF`/`hrowI` table-row contracts, `hbase = ModNStepInvAt ..` --
    the last is `modNStepInvAt_of_stackedLayout`, RealModexpHstepStackedLayout.lean:117).
    This is a per-prime CONFIG assembly, not a layout omega -- moderate, but pure REUSE.
  * `hclean` / `hdstclean` -- cleanliness of the routed decode of `concreteObj`'s output on
    the address register.  `hdstclean` (address wires clean in `obj j f`) follows from the
    seam output's off-block/off-y framing; `hclean` (`CleanLookupAddAtInput` on the post-route
    state) from the route delivering the residue into a clean address register + the seam's
    ctrl/anc/carry/addend cleanliness.  Both are `forall f` frame facts on the composite.

### CLEAN fields  (loop4 frame reuse on the composite obj;route;body[;reduce])
  * `h_cin` / `h_flag` / `h_read` (about `perPrimeStep concreteObj .. f`) -- REUSE
    `loop4BodyWiredRT_preserves` (RealModexpLoop4.lean:962): the body RESTORES ctrl / carry
    (`q_start`) / read (`q_start+2i+2`) clean, framed off the route.  The flag `flagPos` sits
    off the block (`field_hflag_out`) so the body frames it.
  * `hbase_ctrl` / `hbase_anc` / `hbase_carry` / `hbase_addend` / `hbase_ladder` (about
    `perPrimeStepReduced concreteObj .. f`) -- thread the body's clean RESTORE
    (`loop4BodyWiredRT_preserves`) through `gatedReduceRT_returns_clean`
    (RealModexpLoop4Coset.lean:2038), which restores carry/read and FRAMES off every
    non-`flagPos` wire outside the accumulator block (ctrl `0`, ancilla, ladder all off-block
    off-flag).  Frame reuse on the reduced composite.

### CRUX fields  (`hx_def` -- direct;  `hwf` -- THE GAP-3 HEART)
  * `hx_def` -- DIRECT: it DEFINES `x j f := decodeReg(route(concreteObj j f)) + Tf j (r_pj j)`.
    Take `x := fun j f => decodeReg (fun i => q_start+2*i+1) (n+2)
      (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3*wM) (addrBase j))
        (EGate.applyNat (obj j) f)) + Tf j (r_pj j)`; then `hx_def` holds by `rfl`.
  * `hwf` -- THE HEART.  It asserts
        x j f = (decAcc(f) + Tf j (r_pj j)) % trunc  OR  x j f = that + (2^(n+2) - trunc)
    where `decAcc(f) := decodeReg (fun i => q_start+2*i+1) (n+2) f` is the INPUT accumulator.
    With `x j f = decodeReg(route(obj j f)) + Tf j (r_pj j)` (from `hx_def`), `hwf` reduces to
    TWO named obligations:
      (I) ACCUMULATOR-PRESERVATION VALUE LEMMA (the missing crux):
            decodeReg (fun i => q_start+2*i+1) (n+2) (route(concreteObj j f))
              = decodeReg (fun i => q_start+2*i+1) (n+2) f
          i.e. the loop2->loop3 residue-generation (`concreteObj j`) AND the residue route
          (`routeResidue_to_loop4Addr`, which writes ONLY to `addrBase j`) both FRAME OFF the
          loop4 accumulator block `[q_start, q_start+2*(n+2)]`.  The seam's residue register
          (loop3 y-register at `loop3YBase`) and the route target (`addrBase j`) are disjoint
          from the accumulator (`field_hsep` + the accumulator sitting BELOW / disjoint from
          both).  This is a FRAME lemma, but on the concrete `concreteObj` composite -- the
          honest missing named value lemma is:
            `concreteObj_route_preserves_accumulator` :
                decodeReg (accWires) (route(concreteObj j f)) = decodeReg (accWires) f
          provable from `loop2_loop3_obj_at_fixed`'s frame (loop2/loop3 act below/beside the
          accumulator) + `routeResidue_to_loop4Addr_frame` (RealModexpAssembly.lean:2436, the
          route frames off wires != addrBase target).  NOT YET BUILT.
      (II) MOD/WRAP DISJUNCTION (arithmetic, once (I) holds):
          given `y := decAcc(f) + Tf j (r_pj j)` with `y < 2^(n+2)` (no-overflow config) and
          `trunc <= 2^(n+1) <= 2^(n+2)`, `y = (y % trunc) ∨ y = (y % trunc) + (2^(n+2)-trunc)`.
          The LEFT branch holds when `y < trunc`; the RIGHT is the single-wrap runway case
          (`y - trunc < trunc` so `y % trunc = y - trunc`, and `2^(n+2)-trunc` is the wrap gap
          -- exactly the `gatedReduceRebands_holds` well-formed-representative predicate,
          RealModexpLoop4Coset.lean:825).  This is `Nat.div_add_mod` / a two-case `omega` on the
          single-wrap band, given a NO-OVERFLOW config `decAcc(f) + Tf j (r_pj j) < 2^(n+2)`.
    So `hwf` = (I) the concrete accumulator-preservation frame lemma [the genuine circuit
    content, NOT YET BUILT] + (II) a single-wrap arithmetic disjunction [routine].  (I) is the
    precise named obstacle: `concreteObj_route_preserves_accumulator` (a frame lemma on
    `loop2_loop3_obj_at_fixed ; routeResidue_to_loop4Addr` against the accumulator wires),
    plus a NO-OVERFLOW config hypothesis feeding (II).

VERDICT: 10/24 fields (the EASY pure-layout class) discharged as reusable named lemmas with a
non-degenerate witness; SEAM/CLEAN mapped to exact reuse lemmas (`seam_provides_perPrimeStep_hout`,
`loop4BodyWiredRT_preserves`, `gatedReduceRT_returns_clean`); CRUX `hwf` split into (I) the named
frame lemma `concreteObj_route_preserves_accumulator` [the genuine open circuit obligation] + (II)
a routine single-wrap disjunction.  NO monolithic witness assembled (correctly withheld -- the
`forall f` SEAM/CLEAN/CRUX fields are not yet built, so `PerPrimeAdvanceDataV2 concreteObj ..` is
NOT inhabited and the endpoint binder is NOT shrunk).
-/

end

end FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge
