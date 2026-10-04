(* The production `.qppm -> .qec` lowering (docs/design/QPPM_TO_QEC_PASSES.md §8.7, step 9).

   The pass chain (`Lower_passes`), whose passes are proved in Lean and whose output the Lean
   validator checks, compiles every program it covers: only optional passes it implements.
   A multi-code layout (`--layout`, symbolic ranges and family-monomorphic placed gadgets,
   docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3 P2) also runs in the chain since 2026-10-02,
   but its Lean side (the L4 operand map, the L5 multi-family layout) is not proved yet:
   [describe] says so on every such run, and it is never called verified end to end.
   R1 (`Rules1`) compiles the rest until those passes join the chain; [lowering_of] says which
   one runs and why.  On every covered input the two produce the same bytes (`test/r1_corpus_oracle.exe --chain`, on the four
   corpora, by default and with each chain pass). *)

(** The optional passes only R1 implements. *)
let r1_only =
  Optional_passes.[ ccz_twist; autoccz; batch; parallel_toffoli; reset_read; fuse_fanout;
                    pipeline_carry ]

(** Force R1 (`prepare_qec --r1`), to compare with it or to diagnose. *)
let force_r1 = ref false

type lowering = Chain | R1 of string

let lowering_of ~(layout : 'a option) : lowering =
  if !force_r1 then R1 "requested with --r1"
  else (
    ignore layout;
    match List.filter (fun (o : Optional_passes.t) -> !(o.cell)) r1_only with
    | [] -> Chain
    | os ->
        R1 ("optional passes not yet in the verified chain: "
            ^ String.concat ", " (List.map (fun (o : Optional_passes.t) -> o.name) os)))

(** The status of a multi-family layout compiled by the chain. *)
let layout_status =
  "multi-family layout: L4/L5 Lean proof pending, not verified end to end"

let describe ?(layout : 'a option) = function
  | Chain when layout <> None -> "the pass chain (" ^ layout_status ^ ")"
  | Chain -> "the verified pass chain"
  | R1 why -> "R1 (" ^ why ^ ")"

(** Lower with the given choice. *)
let compile_with (l : lowering) ?layout code source =
  match l with
  | Chain ->
      Lower_fuse.reset_counts ();
      Lower_passes.compile ?layout code source
  | R1 _ -> Rules1.compile ?layout code source

(** Lower with the production choice for this layout and these optional passes. *)
let compile ?layout code source = compile_with (lowering_of ~layout) ?layout code source
