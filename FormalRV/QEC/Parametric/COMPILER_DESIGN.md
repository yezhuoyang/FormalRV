# Parametric PPM → surface-code lattice surgery: architecture, and the two blockers

**Status 2026-07-30.** This document records what the compiler must be, what already exists, and the
**two structural obstructions** that three independent designs each hit. It is written so the next
phase does not re-discover them. Everything below carries `file:line`.

---

## §0. The goal

    ANY parametric PPM program (loops stay loops)  →  surface-code lattice surgery
    + correctness proof  →  auditable full-scale Shor resource

Compiling under **explicit named assumptions** is permitted (owner). Silently assuming is not — an
undeclared assumption in a resource audit is the worst available failure.

---

## §1. ★ THE GOOD NEWS: loops need NO new induction

`catalog_chainOK` (`WidthScalingHetero.lean:657-659`) is already

```lean
∀ (es : List (CatalogEntry w g0 s0)), es ≠ [] → chainOK … (es.map (·.g)) (es.map (·.sg)) = true
```

Instantiating `es := (List.range n).flatMap f` applies the theorem to a **symbolic term**. Lean never
evaluates the list; the only obligation is `es ≠ []`. **So chain validity at RSA scale is O(syntax)
proof cost today, for a list that is never materialised.**

`kindChain_LaSCorrectFull` (`WidthScalingHeteroPorts.lean:210-219`) is quantified over **both** width
`w` and an arbitrary chain `ks : List Bool`; `foldPPMProg_zMeas_scales` (`Gidney21/FoldPPMProgScale.lean:90-104`)
takes a symbolic-length `PPMProg` to a proved `LaSCorrectFull`. Source-scanned: **no `native_decide` in
tactic position** anywhere under `LatticeSurgery/WidthScaling*` — the width-symbolic
`zMerge_refValid_sym` / `zMerge_refFunc_sym` (`WidthScalingStep2b.lean:75,256`) replaced the old
fixed-width `decide`s.

This is a genuinely strong engine. The obstructions below are about **what it certifies**, not about
whether it scales.

---

## §2. ★★★ BLOCKER 1 — the ∀-length certificate is INDIFFERENT TO THE PROGRAM

```lean
kindChain_LaSCorrectFull (w : Nat) (ks : List Bool) (hk : ks ≠ []) :
  LaSCorrectFull (weldChain 3 (zChainConn w) ((ks.map (kindEntry w)).map (·.g)))
                 (weldChainSurf 3 …) (heteroStackPorts w ks) (zMergePaulis w) (w + 1) = true
```

The **spec argument is `zMergePaulis w` — fixed, independent of `ks`.** And:

* `portsOK` (`LaSre.lean:397-402`) constrains only cells in `ports`; `heteroStackPorts w ks` places
  ports **only at `k=0` and `k=heteroTop`** (`WidthScalingHeteroPorts.lean:137-143`).
* `chainOK` (`ChainComposition.lean:32-41`) requires per-gadget `valid` + `funcOK` but **no per-gadget
  `portsOK`**.

So the certificate says: *this is a structurally valid, flow-consistent diagram whose two boundary
faces carry `2w` fixed Paulis.* It does **not** say the diagram realises the program's measurement
**sequence**. Replace the compiler by a constant function and the theorem still holds — this is not a
risk, it is already machine-checked in-tree.

**Consequence.** `LaSCorrectFull` cannot be the top-level correctness statement for a compiler. Any
theorem whose only program-dependence flows through it is a look-alike.

---

## §3. ★★★ BLOCKER 2 — the two tracks are DISJOINT

| track | carries | cannot carry |
|---|---|---|
| **LaSre** (`LaSre.lean`, weld algebra, routing) | 3-D pipe geometry, ∀-width/∀-length validity | no code, no distance, no state — **grep for `Matrix`/`StabilizerState`/`Complex` across all 46 files mentioning `LaSCorrectFull`: zero hits** |
| **SurgeryGadget** (`LDPCSurgery`, `SurgeryCorrect`) | Heisenberg semantics (`StabilizerState := List PauliString`, `PPMOperational.lean:66`), `surgery_implements_logical_measurement` | no geometry, no ∀-length composition |

Repo-wide, only **two** files mention both `LaSre` and `SurgeryGadget`: `FormalRV/QEC.lean` (the
umbrella import) and `PPM/Rules/ZXStabilizer.lean:70`, where the `LaSre` occurrence is a **prose
comment** about an importer that has no definition.

**Consequence.** Operator-level correctness (ii) and compositional correctness (iii) cannot today be
conjuncts of one theorem about one object. **Building that bridge is the central task**, not an
incidental step.

---

## §4. Further verified obstructions (do not re-discover)

1. **The emitter is kind-blind.** `grep -n kind Compiler.lean Routing.lean` → **zero hits**.
   `routeLaS g := lrMergeMulti (routeLocalCols g)` (`Routing.lean`) never reads the Pauli kind.
2. **`productGadgets` never reads `f.qubit`** (`AdaptiveDispatch.lean:61-65`) — it is blind to *which*
   qubit a factor acts on. Use the qubit-indexed `productPlaced` (`GadgetToLaS.lean:947`) instead.
3. **`targets_logical_correctly` is true by construction** of `canonicalXSurgery` for **any** vector,
   including all-zeros. `verify_surgery_gadget` therefore cannot tell a genuine logical from garbage;
   genuineness needs `isXLogical`/`isZLogical` **carried separately** (as `SurgeryDemoCNOT.lean:71-73`
   does and `Parametric/Lower.lean` originally did not).
4. **`isXLogical d v` is defined against ONE `d×d` patch** (`RotatedLogical.lean:48-51`) — applying it
   to a multi-patch composite support is a length-mismatched look-alike.
5. **`ancilla_n := 1` everywhere.** All 16 `ancilla_n` values in-tree are 0, 1 or 2; `d` enters only as
   `tau_s`. No d-proportional geometric seam exists.
6. **`exactShorPPMFrame` is `noncomputable`** *and* its flat lowering overflows the interpreter at the
   smallest parameters. **No reflection tactic can ever touch the real Shor program** — every
   `decide`/`native_decide` discharge strategy is blocked at Shor scale by construction.
7. **`ChainExpr.rep n body` cannot express Shor's loop.** Shor's inner bound is index-dependent
   (`for t in 0 .. k-(i+1)`), so a trip-index-independent `rep` is the wrong shape.

---

## §5. THE ASSUMPTION REGISTER

Any resource audit must publish this list. Each entry: what it buys, why it is not dischargeable.

### Physics / fault tolerance
| name | statement | buys | why not discharged |
|---|---|---|---|
| **A-DISTANCE** | merged-code distance `d̃ ≥ c·d_data` | that the merge is protected at all | paper-cited QDistRnd/Cheeger input; repo isolates it as `SurgeryFaultTolerant` (`SurgeryCorrect.lean:570`) |
| **A-NOISELESS** | evaluated with no noise + perfect decoder | that `logicalAction` is a function | decoder correctness explicitly out of scope (`LatticeSurgery/README.md`) |
| **A-PHYSICALITY** | the 1-qubit seam stands in for a ~d-wide strip | decidability at realistic `d` | needs the merge re-modelled with geometry |
| **C-DIST** | `d = 27` meets the RSA-2048 error budget | all per-patch/per-round pricing | `tau_s_sufficient` only checks a **caller-supplied** `d`; `LaSre` has no distance field |

### Layout / routing
| name | statement | buys | why not discharged |
|---|---|---|---|
| **C-ROUTE** | routing area = data area (`FixedBoard.lean:101`) | device total closes with no free parameter (22 071 129) | a layout choice, not a theorem |
| **C-COMPACT** | merges are between adjacent patches (`Geometry.lean:139`) | `progRoutingVolume = merges·3d` (`:147-159`) | placement assumption |
| **C-PATCH** | `2(d+1)²` physical per patch (`DerivedRoutingBridge.lean:51`) | closed-form area | cited to GE2021 §2.14/Fig. 8 |
| **C-FOOTPRINT** | every gadget is `w×1×3` (`WidthScalingHetero.lean:614-627`) | O(1) interface checks | hard-coded in `CatalogEntry` |

### Schedule / magic
| name | statement | buys | why not discharged |
|---|---|---|---|
| **C-MAGIC** | CCZ factory spec (12 000 µs, 2565 qubits) | 1093 factories, 2 803 545 qubits | cited spec |
| **C-REACT** | reaction time + delivery latency | `logicalDepthUs` | cited |
| **C-PIPELINE** | depth is the T-layer reaction chain, not `d·merges` | the ~8 h headline instead of ~58 h serial | repo already pins the ≈2.5× pipelining claim as a **GAP, not a theorem** |
| **C-CATALOG** | every measured product routes to a catalog gadget | that the seam tally is complete | `productGadgets` returns `none` for Y at weight ≥ 2 and for mixed weight-3 |
| **C-SPEC** | boundary-only port spec | the ∀-length certificate at O(1) | **this is Blocker 1** |

### Semantics
| name | statement | buys | why not discharged |
|---|---|---|---|
| **A-FAITHFUL** | compiled logical action = source `progDenote` branch operator | `frameSuccessProb_ge_kappa` transfers to the compiled circuit | needs the §3 bridge |
| **A-EVALUABILITY** | programs discharged by reflection must be computable | the whole `decide` strategy | **false for `exactShorPPMFrame`** |

---

## §6. The route that survives

1. **Do not** make `LaSCorrectFull` the top-level statement (Blocker 1).
2. **Build the bridge** (Blocker 2): a program-dependent port/spec map, so the certificate's spec
   argument is a function of the program rather than the constant `zMergePaulis w`. Until then the
   strongest honest top-level theorem lives on the **SurgeryGadget** track, which has the semantics.
3. **Attribution is per-index**: the theorem must say *the i-th emitted gadget measures the operator
   the i-th PPM statement names*, with the qubit indices, via `productPlaced` (not `productGadgets`).
   Anything weaker survives replacing the compiler by a constant.
4. **Resource** rides on `QecProgS.surgeries`/`rounds` (`Syntax.lean:150,160`) + one generic tally
   homomorphism with `tally f (.rep n b) = n * tally f b` and a soundness theorem
   `tally_eq_expand` — mirroring the already-proved `resource_eq_expand`
   (`CompressedRepeat/ResourceCorrectness.lean:94`). **Do not add a fifth counter family.**
5. **Negative control for the audit**: the reported number must CHANGE when the program changes.
   A tally that survives replacing the program with `skip` is a spreadsheet.


---

## §7. THE LaSCorrectFull BRIDGE — reachable, and how (added after the LaSsynth survey)

An earlier draft of §2/§3 said the correlation-surface verifier could not be reached by wiring.
**That was wrong.** The `PPMProg → (LaSre, Surf)` pipeline already exists:

```lean
GadgetKind   := mem | mZ1 | mX1 | mY1 | mZ4 | zMerge | xMerge | mxzMerge | mzxMerge | mZ3 | mX3 | mxzz3 | …
stmtGadgets  : PPMStmt → List GadgetKind          -- GadgetToLaS.lean:722
progGadgets  : PPMProg → List GadgetKind          -- :726
foldSurfList : PPMProg → List Surf                -- FoldPPMProg.lean:45  ← SURFACES ARE DERIVED
foldPPMProgLaS h conn prog : LaSre                -- :51  = weldChain h conn (foldLaSList prog)
```

Surfaces are read off the gadget catalog, one per statement — **not hand-supplied**. So a compiler
CAN emit a checkable diagram, provided every statement routes to a catalog `GadgetKind`.

### The route

1. **De-parametrize.** `LoopSound.elabS : (String → Nat) → QecProgS → List QecStmtS` unrolls the
   loops at concrete parameters. The verifier only accepts concrete diagrams.
2. **Make the syntax compatible.** Write `QecStmtS → GadgetKind` (axis + arity ↦ catalog entry).
   This is the actual work item; the compiler currently emits `merge axis patches`, the catalog
   wants `zMerge`/`xMerge`/`mZ3`/….
3. **Discharge `LaSCorrectFull`** on the instance.

### ★ QUBIT LAYOUT — the resolution (owner's scoping)

`LaSre` IS positional (`maxI/maxJ/maxK`, pipes at `(i,j,k)`, `ColorI/ColorJ` for boundary
orientation), while our language has only VIRTUAL qubits with no layout. The gap is closed by a
**layout system call**, not by solving placement:

```lean
Board      := { width : Nat, place : Nat → Tile }        -- Geometry.lean:56-58   ← the syscall
CompactFor B merges := ∀ p ∈ merges, manhattan (B.place p.1) (B.place p.2) = 1   -- :139-140
```

`place` maps a virtual qubit to a tile and is SUPPLIED. `CompactFor` is the "good layout"
assumption — every merge is between adjacent tiles — and under it routing volume is a derived
constant `3d` per merge instead of a search (:142-143). Conflict-freedom is then checkable:
`placedSurgeryOp` (:103) plus the theorem that two placed merges conflict iff their operands/routes
overlap (:106).

**Qubits at this layer remain virtual** — not mapped to hardware. Hardware mapping is a later
layer. So the layout assumption is legitimate here, and it is named (`CompactFor`) rather than
implicit.

### Where it will bind — the coverage question

`stmtGadgets` routes through `productGadgets P`, which returns `Option` and yields `none` for
**Y at weight ≥ 2** and for **mixed weight-3** products; `getD []` then SILENTLY DROPS them. So the
coverage question has a precise form: which `PPMStmt` constructors produce a product the catalog can
route? Those are verifiable today. The rest are where a system-call assumption is justified — but
only after the reachable ones are done.

⚠ Two catalog entries (`mY1`, `mxzMerge`) are marked "flow-level, §3½ caveat" in
`GadgetToLaS.lean:537,541` — even some PRESENT gadgets are weaker than the rest. Read before
trusting.

⚠ ALSO: `portsOK` (LaSre.lean:397) takes no `LaSre`, so nothing checks that ports sit on real
boundary cubes or that every boundary port is covered; and the identically-false `Surf` satisfies
`funcOK` for every diagram, so ALL discriminating power comes from `portsOK` pinning boundary bits.
The real negative controls are `delPipe_globally_wrong` / `local_does_not_imply_global`
(Gidney21/ScheduleFlowSoundness.lean:105-119), NOT `verifier_rejects_some_flow` (LaSre.lean:258),
which is a 3-bit parity fact with zero consumers.
