(* The production `.qppm -> .qec` lowering (docs/design/QPPM_TO_QEC_PASSES.md §8.7, step 9).

   The pass chain (`Lower_passes`), whose passes are proved in Lean and whose output the Lean
   validator checks, compiles every program it covers: one declared code (no `--layout`,
   §8.8 Q6) and only optional passes it implements.  R1 (`Rules1`) compiles the rest until
   those passes join the chain; [lowering_of] says which one runs and why.  On every covered
   input the two produce the same bytes (`test/r1_corpus_oracle.exe --chain`, on the four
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
  else
    match layout with
    | Some _ -> R1 "a multi-code layout (--layout) is not in the verified chain"
    | None -> (
        match List.filter (fun (o : Optional_passes.t) -> !(o.cell)) r1_only with
        | [] -> Chain
        | os ->
            R1 ("optional passes not yet in the verified chain: "
                ^ String.concat ", " (List.map (fun (o : Optional_passes.t) -> o.name) os)))

let describe = function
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
