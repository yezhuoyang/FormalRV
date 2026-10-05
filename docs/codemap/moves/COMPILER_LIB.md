# Planned move: stage folders for `compiler/lib`

Status: **designed, not applied.** Waits until formalrv-46 commits its in-flight edits to five `prog_to_qppm` files.

`compiler/lib` is one dune library. The 121 modules (and 13 interfaces) move into stage folders and `compiler/lib/dune` gains `(include_subdirs unqualified)`, so OCaml module names do not change and no OCaml code changes. `compiler_lib.tsv` is the exact old to new path list. `bin/dune` and `test/dune` need no change.

| Folder | Files | What it holds |
|---|---|---|
| `syntax/` | 11 | ASTs, parsers, printers and artifact IO shared by every stage: prog, qppm_ast, qppm_parse, qec_ast, qec_print, qec_text_input, sys_ast, artifact_io, program_source, requires, compile_profile. These are not the bottom layer: they import inputs/ (code, spec_decl, machine_decl, resource_expr; 11 edges) and expr/ |
| `expr/` | 7 | The Gexpr index language and symbolic arithmetic: gexpr, nat_inequality, index_equivalence, loop_reservation(.mli), and the --canon bridge to the verified Lean normaliser (canon_service, canon_emit; canon_emit installs hooks into the Progc, Qec_print and Qec_ast printers) |
| `inputs/` | 13 | Authored inputs other than programs: code, code_lp (generated, checked in), code_layout, machine_decl, factory_decl(.mli), contract_fields(.mli), system_contracts, resource_expr, spec_decl, service_ports(.mli) |
| `prog_to_qppm/` | 12 | .prog -> .qppm front end: progc, ppmc, ctrl_elim, noise_count, prog_check, passes and pass_ir/dict/merge/select/alloc, ppm_ssa. Nothing outside the folder uses them except rotation_synthesis->ppmc and canon_emit->progc |
| `qppm_passes/` | 14 | .qppm admission, plus .qppm -> .qppm rewrites that run before lowering: qppm_admission(.mli), qppm_scope, qppm_call_scope, qppm_effects, qppm_hygiene, qppm_specialize, grid_layers, stream_z, ppm_transfer(.mli), clone_by_family, site_facts, data_footprint |
| `qppm_to_qec/` | 27 | .qppm -> .qec lowering: qec_lowering, the verified lower_* chain, optional_passes, rotation_synthesis, clifford_t_words (generated, checked in), qec_requires, and R1 with its helpers (rules1, local_plan(.mli), call_summary(.mli), recursive_contract(.mli), resource_frame(.mli)). CHECKER CHANGE: this folder now also holds the pipeline-carry optional pass (spacelike, spacelike_chain, spacelike_pass) and its .qec analysis helper qec_blocks. optional_passes.ml registers pipeline-carry as the last '.qppm -> .qec' optional pass, and bin/prepare_qec.ml:136,147 applies Spacelike_pass to R1's output. R1 cannot be split from the chain: lower_alloc (module R = Rules1), lower_fuse, lower_passes, lower_resolve, lower_select and qec_lowering use Rules1 in code. The designer's claim that lower_ir and lower_readout also call it is wrong; they name Rules1 only in comments |
| `qec_admission/` | 14 | One check per .qec invariant, shared by R1, the lower chain, R2 and Sysc_admit: qec_families, qec_operand_families, qec_call_arguments, qec_call_records(.mli), qec_data_capacity(.mli), qec_global_capacity, qec_extraction_targets, qec_rotation_resources, qec_scalar_scope, qec_split_binding, qec_surgery_completion, qec_surgery_preparation |
| `qec_to_sys/` | 22 | The staged .qec -> .sysprog compiler: sysc and 16 sysc_* modules (sysc_lean goes to export/), plus the system-layer helpers it shares with R2: sys_scope, ancilla_prepare, decode_batch, routing_ladder, css_prep |
| `legacy_r2/` | 9 | R2 (.qec -> .sysprog) and the checker of its output: rules2, resource_schedule, decode_response, preparation_outline, sys_expression_sharing, extraction_contract, contracted_extraction, surgery (the verification-boundary note for Rules2.merge_circuit), and ssa_check. CHECKER CHANGE: ssa_check moved here from qppm_to_qec. Of its 6 checks, 5 (check_ancillas, schedule, bits, requests, declared) take a Sys_ast.sys_file. Its users are main.exe's R1+R2 compile path and R2 tests, and no staged sysc_* module uses it. No lib module outside this folder imports any of these 9 |
| `export/` | 5 | Lean exporters and translation-validation data: lean_export, lowering_plan_export, sysc_lean, corpus_manifest(.mli) |

## Live references updated with the move

- Confirmed by an independent git grep of the tracked tree, excluding compiler/lib. The designer's live list is complete; only one count was wrong
- Non-recursive (ROOT/'compiler/lib').glob('*.ml') watch lists and hash/mtime sets. After the move these return nothing, silently. Change to rglob: FormalRV/Examples/{AncillaPreparation:26, DecodeResponse:42, GE2021Const:37, GE2021Masked:56, GE2021Preparation:119, GE2021Round:47}/audit.py; GE2021Masked/contracted_compile.py:26; GE2021Masked/outline_preparations.py:41; ftq_vm/audit_compiled_maintenance.py:86; scripts/audit_ge2021_qec_input.py:37; scripts/audit_ge2021_data_capacity.py:120 (COMPILER/'lib'). 1 each
- FormalRV/Examples/GE2021PreparationShared/audit.py:63 (2): glob('*.ml') and glob('*.mli')
- FormalRV/Examples/RoutingLadder/audit.py:28-29,41 (2, CORRECTED from 1): a glob watch list and a glob-based mtime freshness assert
- FormalRV/Examples/SizedDecode/audit.py:50,57 (2): glob watch list and glob-based mtime freshness assert
- FormalRV/Examples/DecoderPorts/audit.py:58,66 (2): glob watch list, and stat() of compiler/lib/resource_schedule.ml, which raises FileNotFoundError after the move
- FormalRV/Examples/StreamingMaintenance/audit.py:24,25,27 (3): explicit compiler/lib/rules2.ml and decode_batch.ml, plus a glob
- FormalRV/Examples/HierarchicalScalability/audit.py:48 (1): 'lib/resource_schedule.ml' relative to compiler/
- ftq_vm/audit.py:54,68 (3): explicit compiler/lib/resource_schedule.ml (twice) and compiler/lib/rules2.ml. Line 90 of ftq_vm/audit_compiled_maintenance.py names compiler/lib/dune, which stays valid
- scripts/audit_local_system_resources.py:87 (1): (build/'lib').glob('*.ml') over _build/default/lib, which dune mirrors into subfolders. Change to rglob
- scripts/gen_clifford_t_words.py:17 (1 live; lines 1 and 8 are docstring): default TARGET compiler/lib/clifford_t_words.ml. Repoint it to compiler/lib/qppm_to_qec/, or a regeneration creates a duplicate module
- scripts/sysc_idle_fault_control.sh:13,14 (2): grep and sed -i on lib/sysc_expand.ml (claimed by formalrv-45)
- scripts/strip_name_prefixes.py:130 (1): PRE_PATCHES key compiler/lib/progc.ml in a one-shot rewriter that has already been applied
- scripts/codemap/codemap.py:48,56: compiler/lib indexed with recursive=False in SOURCE_DIRS and REF_DIRS. Set both to True
- docs/codemap/owners.json:41,69 (claim patterns compiler/lib/sysc*.ml, {requires,qec_requires}.ml, {progc,...}.ml), read by codemap.py, move.py and retire.py; docs/codemap/areas.json (24 path patterns); docs/codemap/findings.json (33 paths)
- Hash receipts (data): 29 tracked JSONs map compiler\\lib\\x.ml to sha256. I recomputed every hash: none of the 29 is fully fresh, so they are already stale. Regenerate them rather than rewriting paths. Readers include AncillaPreparation/audit_proofs.py:97, GE2021Preparation/audit_proofs.py:31 and audit_resource_proofs.py:92
- No references in compiler/test, compiler/bin, any dune file (test/dune deps use only ../bin and ../examples), or CI code (ocaml_compiler_ci.yml:4 is a comment about the deleted nat_poly.ml)
- Docstring-only references that are prose, all already in the designer's prose count: scripts/check_prover_certificates.py:7, scripts/make_yoked_code.py:9,51, scripts/noise/noise_counts.py:3, compiler/{README,FORMALIZATION_REFACTOR,RECURSION_CORRECTNESS_TARGET}.md, checklist

## Notes

- Layering is not a DAG. My scan (chk_deps.json) finds these back-edges: syntax->inputs (11, e.g. qppm_ast->code, prog->spec_decl, qppm_parse->machine_decl, requires->resource_expr; the designer missed this) and syntax->qec_admission (qec_text_input->qec_families); expr->prog_to_qppm (canon_emit->progc); qec_admission->qec_to_sys (qec_call_arguments and qec_scalar_scope ->sys_scope); qppm_passes->qppm_to_qec (6: lower_desugar, optional_passes, rotation_synthesis); qppm_to_qec->prog_to_qppm (rotation_synthesis->ppmc); qppm_to_qec->legacy_r2 (spacelike_pass->rules2). None of these affects the build
- My change introduces the spacelike_pass->Rules2.port_linear edge (spacelike_pass.ml:56,128). R2 can therefore be retired only after port_linear moves out of rules2, e.g. into qec_blocks. This is the codemap finding's open 'promote or retire with R2' question, made explicit. By role, the pass belongs to .qppm -> .qec
- rotation_synthesis (used by rules2, sysc_expand and sysc_listing), qec_blocks (used by rules2), and css_prep, decode_batch, sys_scope and ancilla_prepare (used by R2 and the staged chain) are placed by their primary role
- The glob watch lists fail silently and would report fresh caches over zero compiler files. Switch them to rglob in the same commit
- If gen_clifford_t_words.py runs with its old default, dune will reject the duplicate module
- codemap.py indexes compiler/lib non-recursively. Until that is fixed, codemap status and search lose the OCaml modules, and stale owners.json patterns drop claim protection
- spacelike_pass.ml is untracked although committed bin code needs it. A git mv-based script will fail on it, and a clean checkout of HEAD does not build. Tell its owner
- Shared tree: 5 lib files have uncommitted edits. Stage only your own renames
- The ~13 private compiler/_build_* directories each rebuild in full on their next dune run
