"""Write the hand-curated raw tables that sit beside INVENTORY.md:
  raw/top40_real_duplicate_groups.md   (category 6)
  raw/cat7_legacy_refs.tsv             (category 7)
"""
import json
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

real = {x["name"]: x for x in json.load(open(C.JOB + "/raw/cat6_real_duplicates_today.json", encoding="utf-8"))}
# (lemma, proposed home, why that module)  -- home = the module that defines the statement's constants;
# where the 2026-10-04 register (docs/codemap/duplicates.json) names a different file it is noted.
TOP = [
    ("mem_stride1", "QParamSpec/Basis/Rail.lean", "defines strideWires (:2175)"),
    ("superOf_map", "Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean", "defines superOf (:262)"),
    ("superOf_congr", "Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean", "defines superOf"),
    ("forgetRest_add", "QParamSpec/Basis/ForgetMix.lean", "forgetRest is QParamMeaning.lean:754; ForgetMix is its lemma file (register)"),
    ("forgetRest_smul", "QParamSpec/Basis/ForgetMix.lean", "same"),
    ("forgetRest_zero", "QParamSpec/Basis/ForgetMix.lean", "same"),
    ("mem_restWires", "QParamSpec/Basis/ForgetBasis.lean", "defines restWires (register)"),
    ("uc_eval_X_eq", "Core/UnitarySem/UnitarySemantics.lean", "defines uc_eval (:406)"),
    ("cEvalMeasPure1", "Core/DensitySem.lean", "defines c_eval (:53)"),
    ("cEvalMeasPure2", "Core/DensitySem.lean", "defines c_eval"),
    ("f_to_vec_congr_below", "Core/QuantumLib.lean", "defines f_to_vec (:78); register says Arithmetic/Correctness.lean"),
    ("sgn_xor", "Core/QuantumLib.lean", "single home for sgn (register)"),
    ("hh_sq", "Core/PadAction/PadActionGateEntry/FToVecBridge.lean", "register"),
    ("hh_star", "Core/PadAction/PadActionGateEntry/FToVecBridge.lean", "register"),
    ("foldl_congr_mem", "Core/FoldMax.lean", "pure List lemma; FoldMax already holds foldl_congr_fn (:88)"),
    ("foldl_add_init", "Core/FoldMax.lean", "pure List lemma; register keeps QEC/Circuit/ExtractionCount.lean"),
    ("sumBelow_mono", "Core/Symbolic/NExpr.lean", "defines sumBelow (:140); both copies in claimed Compile/SysPasses"),
    ("decodeReg_lt_two_pow", "Arithmetic/Adder.lean", "defines decodeReg (:28)"),
    ("decodeReg_testBit", "Arithmetic/Adder.lean", "defines decodeReg"),
    ("tcount_reverse", "Shor/GidneyInPlace/Gate/Def/GateReversible.lean", "defines Gate.reverse (:29)"),
    ("applyNat_downGate_seed", "QParamSpec/Basis/Rail.lean", "defines downGate (:2721)"),
    ("hasCall_false_of_noCall", "QParam/GateLang.lean", "defines Circ.noCall (:1249) and Circ.hasCall (:1135); register keeps CircGround.lean"),
    ("depth_substE", "QParam/Elab.lean", "defines depth (:806); CircGround.lean:128 holds a second `depth` (leaves 0, not 1)"),
    ("cost_add_eq", "QParamSpec/Basis/CostAlgebra.lean", "Cost algebra lemma file (Cost is GateLang.lean:1921)"),
    ("cif_toBaseCom", "Shor/ProgramAdapters/Semantics/BaseCom/CircBaseComBridge.lean", "lemma file of Circ.toBaseCom (register)"),
    ("evalF_iteCmp_any", "QParamSpec/QParamExpr.lean", "defines SExpr.evalF (:380)"),
    ("evalF_div_any", "QParamSpec/QParamExpr.lean", "defines SExpr.evalF; copies in claimed Gidney2025"),
    ("twice_value", "QParamSpec/QParamExpr.lean", "defines SExpr.evalF; three per-paper PrintedSpec copies (claimed)"),
    ("aff_value", "QParamSpec/QParamExpr.lean", "defines SExpr.evalF and Ctx.lookupVar (:92)"),
    ("bandReadsProb_of_sum_outer", "QParamSpec/Basis/FourierReadout.lean", "bandReadsProb is QParamMeaning.lean:1047 (register)"),
    ("gram_eq_fibre_normSq", "QParamSpec/Basis/FourierReadout.lean", "register"),
    ("sum_pairs", "QParamSpec/Basis/IQFTUniform.lean", "register (make it public)"),
    ("projector_one", "QParamSpec/Hoare/RecordPartition.lean", "defines projector (:23); register keeps RecordMeasurement.lean"),
    ("record_eval", "QParamPPM/TRecordAllocation.lean", "register"),
    ("exp_neg_pi_I", "QFT/IQFTCircuitCorrectness/CircuitActionColumns.lean", "register (pure Mathlib fact; first general user)"),
    ("star_sqrt2_half", "Shor/MeasuredANDUncompute.lean", "register (pure Mathlib fact)"),
    ("foldl_modify_cases", "QParam/DepthOne.lean", "register; with foldl_modify_notMem, getD_modify_eq, getD_replicate_zero, mem_le_foldl_max, stepSched_toff (six groups, same two files)"),
    ("sameE_eval", "Compile/Passes/FusePassSound.lean", "defines sameE; FusePassSoundL is the copy"),
    ("related_output", "Compile/Execution/DynamicReplay.lean", "pure List.Forall₂ lemma, three Compile/Execution files"),
    ("two_pow_succ_le", "one shared arithmetic file for the three papers' Compilation/Admission (owner to name; all copies claimed)",
     "pure Nat lemma; with two_pow_lt, half_pow, release_offset, mul_step, pieces_one (six groups, three papers each)"),
]
with open(C.JOB + "/raw/top40_real_duplicate_groups.md", "w", encoding="utf-8") as f:
    f.write("# Top 40 real duplicate-lemma groups and their proposed homes (2026-10-10)\n\n")
    f.write("Source: `python scripts/check_duplicate_theorems.py` (338 IDENTICAL, 102 SIMILAR), classified by `cat6_lemmas.py`; "
            "homes checked against `docs/codemap/duplicates.json` (the 2026-10-04 register) and the code map's declaration index. "
            "`claimed` counts the copies inside a path that `docs/codemap/owners.json` claims: those copies are removed by, or with, the claimant.\n\n")
    f.write("| # | Lemma | Copies | Tier | Proposed home | Why | Copies now | Claimed |\n|---|---|---|---|---|---|---|---|\n")
    for i, (name, home, why) in enumerate(TOP, 1):
        x = real.get(name)
        if not x:
            f.write(f"| {i} | `{name}` | ? | ? | `{home}` | {why} | (not in today's run) | |\n")
            continue
        files = "; ".join(p.replace("FormalRV/", "").replace(".lean", "") for p in x["files"])
        f.write(f"| {i} | `{name}` | {x['n']} | {x['tier'].lower()} | `{home}` | {why} | {files} | {x['claimed']} of {x['n']} |\n")
    f.write("\nFamilies of whole-file twins are not in this table: their lemmas follow duplicated definitions and are removed by merging "
            "the files (see INVENTORY.md, category 6). Full classified list: `cat6_identical_classified.tsv`; every real group with its "
            "register home: `cat6_real_duplicates_today.json`.\n")
missing = [n for n, _, _ in TOP if n not in real]
print("top40 written; names not found in today's run:", missing)

r = json.load(open(C.JOB + "/raw/cat7_legacy_refs.json", encoding="utf-8"))
with open(C.JOB + "/raw/cat7_legacy_refs.tsv", "w", encoding="utf-8") as f:
    f.write("group\titem\tlean_code\tlean_comment\tscripts\tocaml\tftq_vm\tCI\tdocs\tother_FormalRV_files\tfirst_live_references\n")
    for g, items in r.items():
        if g.startswith("code-map"):
            continue
        for it in items:
            c = it["counts"]
            live = []
            for k in ("CI", "scripts", "ocaml", "ftq_vm", "lean-code"):
                live += it["first"].get(k, [])[:3]
            f.write(f"{g}\t{it['item']}\t{c.get('lean-code',0)}\t{c.get('lean-comment',0)}\t{c.get('scripts',0)}\t{c.get('ocaml',0)}\t"
                    f"{c.get('ftq_vm',0)}\t{c.get('CI',0)}\t{c.get('docs',0)}\t{c.get('FormalRV-nonlean',0)}\t{'; '.join(live)}\n")
print("cat7 tsv written")
