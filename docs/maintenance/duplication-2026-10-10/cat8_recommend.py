"""Category 8, part 2: cause group and recommendation per FAILED module (hand-assigned from the first
error and the reference evidence), and how many blocked modules each repair group releases."""
import collections
import json
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

d = json.load(open(C.JOB + "/raw/cat8_failed_modules.json", encoding="utf-8"))
SCR = "writes a progress file into compiler/_scratch at elaboration"
CHG = "a shared definition changed under it"
FIX = "reads a fixture that is not checked in"
STALE = "the checked-in artifact no longer satisfies the pinned certificate"
LANE = ("DELETE with the lane, or regenerate (owner decision): the off-root DJ/Grover compile-certificate lane "
        "(65 modules; 45 named by nothing, 19 only by docs) pins equalities against an older compiler output.")
REC = {
    "Compile.System.Physical.SystemArenaPrimitive": ("A", "imports lost in the subfolder move",
        "REPAIR (S): import SystemCheckPhase, SystemCheckAddressing, SystemKeyLayout, SystemCheckPrimitive (all exist). "
        "Live: named by scripts/drivers/CheckSystemResources.ps1; 4 blocked behind it."),
    "QParamSpecSys.Materialize.LinearMaterialize": ("B", CHG,
        "REPAIR (S): `IdxExpr.eval` is now a macro for `Symbolic.NExpr.eval` (QParamQEC/IdxExpr.lean:89). "
        "Live: cited by GE2021Readout audit files; 209 blocked behind it."),
    "QParamSpecPPM.Resources.ResourceExpressions": ("B", CHG,
        "REPAIR (S): add the `NExpr.tableMax` arm (Core/Symbolic/NExpr.lean:67). Live: imported by "
        "scripts/emitters/EmitQppmExamples.lean; 5 blocked behind it."),
    "Examples.ExtractionTargets.Quantum": ("B", CHG,
        "REPAIR (S): `ExtractSite` gained `efan` (QParamQEC/Syntax.lean:92); use named fields. README-cited only."),
    "Examples.ScheduledExtraction.InputPrograms": ("B", CHG,
        "REPAIR (S): same `ExtractSite.efan` cause. Cited by its README, QParamSpecSys/QUANTIFIED_FAMILIES.md and a "
        "hash in Examples/DecoderPorts/AUDIT.json; 1 importer blocked."),
    "Examples.CompactRouting.ClockReturns": ("B", CHG,
        "REPAIR (S) or DELETE: `GuardedBoundaryClock.fits` exists (QParamSpecSys/Guarded/GuardedBoundaryClock.lean:71) "
        "but is not in scope. Cited only by two JSON audit reports; no importer."),
    "Examples.GadgetServices.MachineBatchFamily": ("B", CHG,
        "REPAIR (S): parse error (term syntax drift). Cited by bare name in QParamSpecSys/VM_CERTIFICATES.md, "
        "QUANTIFIED_FAMILIES.md and Examples/GadgetServices/MACHINE_VARIANTS.md; 3 blocked behind it."),
    "Examples.GE2021Const.Resource": ("C", SCR,
        "REPAIR (S, one change for the family): drop the `set_option sys.resource.progressFile "
        "\"compiler/_scratch/resource-review/...\"` side effect. Cited by its AUDIT.json and proof_audit.py."),
    "Examples.GE2021Preparation.Input": ("C", SCR, "REPAIR (S): same cause; 18 modules blocked solely by it."),
    "Examples.GE2021Round.Input": ("C", SCR, "REPAIR (S): same cause; an ancestor of 212 blocked modules."),
    "Examples.ScalableLifetimeSelection.ResidentInput": ("C", SCR, "REPAIR (S): same cause; 2 blocked."),
    "Examples.SharedMaintenance.Resource": ("C", SCR, "REPAIR (S): same cause; cited by RoutingLadder audit files."),
    "Examples.SharedPreparation.Surface": ("C", SCR, "REPAIR (S): same cause; cited by GE2021PreparationShared audit files."),
    "Examples.CompilerExport.InjectionBoundaryCertificate": ("D", FIX,
        "REPAIR (M) or move: reads compiler/examples/checked_injection.sysprog, produced by dune inside "
        "scripts/drivers/CheckSystemResources.ps1 into compiler/_scratch and never committed (compiler/examples "
        "tracks no .sysprog). Commit the fixture as a stage folder, or move the four modules to the driver's test tree."),
    "Examples.CompilerExport.StructuredSystemCertificate": ("D", FIX, "as above (checked_structured.sysprog)."),
    "Examples.CompilerExport.SurgeryConsumerResourceCertificate": ("D", FIX, "as above (checked_consumer.sysprog)."),
    "Examples.CompilerExport.SystemResourceCertificate": ("D", FIX, "as above (checked_system.sysprog)."),
    "Examples.AutomaticRenaming.Proofs": ("E", STALE,
        "REPAIR (S-M): the spec lacks the budget fields `readBudget` needs. Live: ftq_vm/audit_compiled_maintenance.py."),
    "Examples.DJ.SystemSpec": ("E", STALE,
        "REPAIR (S-M): same `readBudget` cause. Live: scripts/drivers/CheckDJSystemSpec.ps1."),
    "Examples.DJ.OracleLayout": ("E", STALE, LANE + " 15 blocked behind it."),
    "Examples.DJ.ScopedCompilation": ("E", STALE, LANE),
    "Examples.Grover.ProgramLayout": ("E", STALE, LANE + " 11 blocked behind it."),
    "Examples.Grover.ScopedCompilation": ("E", STALE, LANE),
    "Examples.DJ.CompiledResources": ("E", STALE, LANE + " (`qppm_resource_def: missing resource field`.)"),
    "Examples.Grover.CompiledResources": ("E", STALE, LANE + " (same error.)"),
    "Examples.Grover.CompilationScope": ("E", STALE, LANE + " (a `simp` lemma name now resolves to a function.)"),
    "Examples.FrameTraversal.Bounds": ("F", "resource limit",
        "REPAIR (S) or DELETE: heartbeat timeout in `whnf`; README-cited only, no importer."),
    "Examples.GE2021PreparationShared.Input": ("F", "resource limit",
        "REPAIR (M): Lean exited 3221226505 (0xC0000409, stack exhaustion on Windows); 95 blocked behind it; cited by "
        "13 audit files. Re-run on Linux before changing the proof."),
    "Examples.GE2021Readout.MaintenanceSource": ("F", "resource limit",
        "REPAIR (M): `(kernel) deep recursion detected` at :61; 161 blocked behind it; cited by GE2021Readout proofs.json."),
}
rows = d["failed"]
with open(C.JOB + "/raw/cat8_failed_modules.tsv", "w", encoding="utf-8") as f:
    f.write("group\tmodule\tlines\tcause\tfirst_error\tlean_importers\tblocked_behind\tsole_cause_of\tnamed_by_script_CI_OCaml\tnamed_by_docs_json\trecommendation\n")
    for r in sorted(rows, key=lambda r: REC[r["module"].replace("FormalRV.", "")][0]):
        g, cause, rec = REC[r["module"].replace("FormalRV.", "")]
        f.write(f"{g}\t{r['module']}\t{r['lines']}\t{cause}\t{r['first_error'][:240]}\t{len(r['lean_importers'])}\t{r['blocked_behind']}\t"
                f"{r['blocked_sole']}\t{[x[0] for x in r['codemap_refs']][:3]}\t{(r['nonlean_ref_files'] or [])[:3]}\t{rec}\n")
print(collections.Counter(REC[r["module"].replace("FormalRV.", "")][0] for r in rows), len(REC))

S = "D:/formalrv_work/soundness-20261010/scratch/"
status = json.load(open(S + "outside_status.json", encoding="utf-8"))
c = C.db()
imports = collections.defaultdict(set)
for s, t in c.execute("select src,dst from edges"):
    imports[s].add(t)


def deps(m):
    seen, todo = set(), [m]
    while todo:
        x = todo.pop()
        for y in imports.get(x, ()):
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


failed = {m for m, s in status.items() if s == "FAILED"}
blocked = [m for m, s in status.items() if s == "blocked"]
anc = {b: deps(b) & failed for b in blocked}
bygroup = collections.defaultdict(set)
for k, (g, _, _) in REC.items():
    bygroup[g].add("FormalRV." + k)
fixed = set()
for g in ("C", "B", "A", "F", "D", "E"):
    ms = bygroup[g]
    only = sum(1 for b in blocked if anc[b] and anc[b] <= ms)
    fixed |= ms
    cum = sum(1 for b in blocked if anc[b] <= fixed)
    print(f"group {g}: {len(ms)} failed; blocked solely by this group: {only}; cumulative released after repairing C,B,A,F,D,E in order: {cum}")
