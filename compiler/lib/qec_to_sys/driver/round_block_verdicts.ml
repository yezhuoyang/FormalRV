(* `local-rounds`: L2b's judgement of the listing's round blocks, and what the listing's checkers read. *)

open Sysc_ir
open Stage_trace
open Compile_job
open Listing_report

(* `local-rounds`: L2b did not prove a call of each of these round helpers (the helper, the
   call).  The rule then does not apply to them: the compile is run again with them routed. *)
exception Reroute of (string * string) list

let checked ({ machine; code; f; adm; _ } : t) (records : Frame_facts.records) ~local_rounds
    ~(placed : unit_ list) : listing_inputs =
  {
    lmachine = machine;
    lcode = code;
    lqec = f;
    lfamily = adm.Sysc_admit.data_family;
    lextent = Frame_facts.program_extents records;
    lasc = placed;
    lrecursive = Hashtbl.fold (fun n _ acc -> n :: acc) Sysc_alloc.recursions [];
    llocal_rounds = local_rounds;
  }

(* A pass with no helper routed yet: L2b's judgement before the contracts are derived.
   It reads the listing's parameters, gadgets, body and totals, which are final here, and not its
   contract block; a helper it does not prove keeps its routes whatever follows, so that pass is
   abandoned now and not after C1 (GidneyEkera2021: 20 of the first pass's 25 minutes).  This only
   abandons a pass: a refusal is left to the judgement of the finished listing below.  The
   judgement of a pass that is kept is kept too, with the digest of everything it read
   (Round_blocks.round_blocks_reads): the finished listing is judged again unless it reads the
   same. *)
let early ({ machine; code; f; routed; _ } as job : t) records (file : Sys_ast.sys_file) :
    (Digest.t * Round_blocks.round_block_counts) option =
  if (not !Expand_checks.local_rounds) || routed <> [] then None
  else begin
    let early = { file with Sys_ast.mblock = []; sblock = [] } in
    (* SYSC_DUMP_EARLY=path (development): this listing in the format of SYSC_DUMP_LISTING, written
       before the judgement, so that `SYSC_REPLAY_L2B` can read a pass the judgement abandons *)
    dump "SYSC_DUMP_EARLY" (fun () ->
        ( checked job records ~local_rounds:true ~placed:[],
          early,
          listing_tables (),
          !Expand_maintenance.explicit_maintenance ));
    let reads = Round_blocks.round_blocks_reads ~machine ~code f early in
    match
      timed "L2b round blocks, early" (fun () ->
          try Some (Round_blocks.round_blocks ~machine ~code f early) with Listing_walk.Refusal _ -> None)
    with
    | None -> None
    | Some b -> (
        match (b.Round_blocks.rb_unproved, reads) with
        | [], Some d -> Some (d, b)
        | [], None -> None
        | more, _ -> raise (Reroute more))
  end

(* L2b's judgement of this listing, made once (the listing report below
   reads it): the early one above when this listing reads the same as the one it judged (they
   differ in the machine and contract blocks, which L2b does not read), else a new one.  A round
   helper with a call that is not proved keeps its routes: the compile is run again with it
   routed, and judged again.  A helper that is already routed has no exempt gate, so L2b does
   not read its calls; were one reported, the report refuses. *)
let final ({ machine; code; f; routed; _ } : t) kept (file : Sys_ast.sys_file) :
    (Round_blocks.round_block_counts * bool) option =
  if not !Expand_checks.local_rounds then None
  else begin
    let b, how =
      timed "L2b round blocks" (fun () ->
          try Round_blocks.round_blocks_or_kept ?kept ~machine ~code f file
          with Listing_walk.Refusal m -> refuse "L2 (round blocks) refused: %s" m)
    in
    (match List.filter (fun (h, _) -> not (List.mem_assoc h routed)) b.Round_blocks.rb_unproved with
    | [] -> ()
    | more -> raise (Reroute more));
    Some (b, how = `Kept)
  end
