(* The production `.qppm -> .qec` lowering (docs/design/QPPM_TO_QEC_PASSES.md §8.7, step 9).

   The pass chain (`Lower_passes`), whose passes are proved in Lean and whose output the Lean
   validator checks, compiles every program it covers: only optional passes it implements.
   A multi-code layout (`--layout`, symbolic ranges and family-monomorphic placed gadgets,
   docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3 P2) also runs in the chain since 2026-10-02,
   but its Lean side (the L4 operand map, the L5 multi-family layout) is not proved yet:
   [describe] says so on every such run, and it is never called verified end to end.
   R1 (`Rules1`) compiles the rest until those passes join the chain; [lowering_of] says which
   one runs and why.  On every covered input the two produce the same bytes (`tools/r1_corpus_oracle.exe --chain`, on the four
   corpora, by default and with each chain pass). *)

(** The optional passes only R1 implements. *)
let r1_only =
  Optional_passes.[ ccz_twist; autoccz; batch; parallel_toffoli; uniform_fixups; pipeline_carry; transversal_gates; transversal_s; transversal_autoccz; transversal_ghz; record_fanout ]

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

(** `reset-read` in the chain (2026-10-12; `Lower_fuse.match_reset`, the readout leaf's `reset`):
    R1's rule and bytes, but no Lean pass covers it yet, so a program lowered with it is not
    verified end to end. *)
let reset_read_status =
  "`reset-read`: lowered by the chain, Lean pass pending, not verified end to end"

(** The S-ACCX constructs the chain lowers (`when !m`, `prepare |AutoCCZ>`;
    docs/design/CCZ_SELECTION_PASS.md §8.12): byte-identical to R1, but no Lean L4/L5 rule covers
    them yet (§8.15: `when !` has its source meaning in `Instrument`; `|AutoCCZ>` is still a leaf
    the canonical source algebra refuses), so a program that uses one is not verified end to end. *)
let s_accx_status =
  "`when !` / `|AutoCCZ>`: lowered by the chain, L4/L5 Lean proof pending, not verified end to end"

let rec uses_s_accx (p : Qppm_ast.ast) : bool =
  match p with
  | Qppm_ast.CondNot _ | Qppm_ast.PrepMagic (Qppm_ast.AutoCczState, _) -> true
  | Qppm_ast.App (a, b) | Qppm_ast.Ite (_, a, b) -> uses_s_accx a || uses_s_accx b
  | Qppm_ast.ForRange (_, _, _, b) | Qppm_ast.ForRangeH (_, _, _, b)
  | Qppm_ast.ForRangeDown (_, _, b) | Qppm_ast.Cond (_, b) | Qppm_ast.Embed (_, b) -> uses_s_accx b
  | _ -> false

(** Whether a source uses an S-ACCX construct, in its body or any gadget. *)
let source_uses_s_accx (f : Qppm_ast.qppm_file) : bool =
  List.exists (fun (g : Qppm_ast.gadget) -> uses_s_accx g.gbody) f.Qppm_ast.gadgets
  || (match f.Qppm_ast.prog_body with Some b -> uses_s_accx b | None -> false)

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

(** `record-fanout` applies where R1 lowers the program (local application, owner decision).  It is
    R1's alone, so turning it on lowers the whole program with R1, and R1 refuses what only the chain
    lowers, a shifted call under a multi-family layout among them (#30: Gidney2025's `gLoop1`, whose
    `stream-z` call sits at a shift).  When it is the only R1-only option on and R1 refuses, the
    program is lowered as with the option off, and a line says it was not applied.  [last_used] is the
    lowering that produced the last result, for the driver's checks after it. *)
let record_fanout_fallback : string option ref = ref None
let last_used : lowering option ref = ref None

let compile_local (l : lowering) ?layout code source =
  let on = List.filter (fun (o : Optional_passes.t) -> !(o.cell)) r1_only in
  match l with
  | R1 _ when not !force_r1 && on = [ Optional_passes.record_fanout ] -> (
      record_fanout_fallback := None;
      last_used := Some l;
      let refusal = match compile_with l ?layout code source with
        | r -> Ok r
        | exception Rules1.Refuse1 why -> Error why in
      match refusal with
      | Ok r -> r
      | Error why ->
          let cell = Optional_passes.record_fanout.cell in
          cell := false;
          let off = Fun.protect ~finally:(fun () -> cell := true) (fun () -> lowering_of ~layout) in
          record_fanout_fallback := Some why;
          Printf.eprintf "record-fanout: not applied: R1, which alone implements it, refuses this program (%s); \
                          lowered as with the option off, by %s\n%!" why (describe ?layout off);
          cell := false;
          last_used := Some off;
          Fun.protect ~finally:(fun () -> cell := true) (fun () -> compile_with off ?layout code source))
  | l -> last_used := Some l; compile_with l ?layout code source

(** Lower with the production choice for this layout and these optional passes. *)
let compile ?layout code source = compile_local (lowering_of ~layout) ?layout code source
