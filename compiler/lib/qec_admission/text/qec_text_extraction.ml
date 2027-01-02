(* The .qec reader: `extract ADDR [over FAM[PLO,PHI)] [phase=NAME] rounds=R using ancilla[..) -> syndrome[..)`. *)

open Qec_ast
open Gexpr
open Qec_text_operands
open Qec_text_scope

(* ADDR followed by an optional clause *)
let optional_clause ~(word : string) ~(expected : string) (text : string) : string * string option =
  match split word text with
  | [ a ] -> (a, None)
  | [ a; clause ] when a <> "" -> (a, Some clause)
  | _ -> bad expected

(* The extraction of the open merge measures every check of every parent block; with `phase=`, that phase of
   every parent whose code declares check phases and every check of a parent whose code declares none
   (`Code.parent_phase`): a copy between a yoked block and a plain patch runs on the block's every-round
   phase, its other phases staying on their own period (YOKED_COLD_STORAGE_PROPOSAL.md, P4). *)
let check_parent_phases (scope : t) (parents : ltarget) (phase : string) : unit =
  let declares (f : lfactor) =
    match declared_code scope f.lfam with
    | None -> false
    | Some code -> ( try Code.parent_phase code (Some phase) <> None with Failure message -> bad message)
  in
  if List.filter declares parents = [] then
    bad ("`phase=" ^ phase ^ "` on a merge none of whose parents' codes declares check phases")

(* One declared check phase of the block's own code (YOKED_COLD_STORAGE_PROPOSAL.md, P1) *)
let check_block_phase (scope : t) (family : string) (phase : string) : unit =
  match declared_code scope family with
  | None -> bad ("`phase=" ^ phase ^ "` on family `" ^ family ^ "`, whose code is not a declared code block")
  | Some code ->
      if not (List.exists (fun (p : Code.phase) -> p.Code.pname = phase) code.Code.phases) then
        bad ("code `" ^ code.Code.name ^ "` declares no check phase `" ^ phase ^ "`")

(* `over FAM[PLO,PHI)`: a family merge extracted per block of its members' block range
   (`Qec_ast.extract_site.erange`) *)
let member_range (merge : merged_blk option) (parents : ltarget) (text : string) : string * band =
  let text = trim text in
  let family =
    match String.index_opt text '[' with
    | Some i when i > 0 -> identifier (trim (String.sub text 0 i))
    | _ -> bad "expected `over FAM[PLO,PHI)`"
  in
  (match merge with
  | Some { mfan = Some members; _ } ->
      if family <> members.ffactor.lfam then
        bad
          ("`over " ^ family ^ "[..)` names a family other than the merge's members' family `"
         ^ members.ffactor.lfam ^ "`")
  | _ -> bad "`over` is allowed only on the extraction of a `* PROD` family merge");
  if List.exists (fun (p : lfactor) -> p.lfam = family) parents then
    bad
      ("`over " ^ family ^ "[..)`: a fixed parent of the merge is in family `" ^ family
     ^ "`, so its block could be extracted twice in one round");
  (family, band family text)

(* The address read, the blocks whose checks it measures, and the open merge when it is the one addressed *)
let extracted (scope : t) (addr : string) : saddr * ltarget * merged_blk option =
  let family, _ = named_group addr in
  match scope.merge with
  | Some (m, operands) when family = m.mname ->
      let a = address (FFam (m.mty, Lit 1, m.mname) :: scope.families) addr in
      if a.blk <> Lit 0 || a.log <> Lit 0 then bad "a merge is addressed at [0][0]";
      (a, operands, Some m)
  | _ ->
      let a = address scope.families addr in
      let block =
        { lfam = a.fam; patch = a.blk; logical = a.log; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None }
      in
      (a, [ block ], None)

let extract (scope : t) (text : string) : prog =
  let addr, rest = pair " rounds=" (drop 8 text) in
  let addr, phase =
    optional_clause ~word:" phase=" ~expected:"expected `extract ADDR [phase=NAME] rounds=...`" addr
  in
  let ephase = Option.map identifier phase in
  let addr, over =
    optional_clause ~word:" over " ~expected:"expected `extract ADDR [over FAM[PLO,PHI)] rounds=...`" addr
  in
  let rounds, rest = pair " using " rest in
  let anc, dst = pair " -> " rest in
  let eblk, parents, merge = extracted scope addr in
  Option.iter
    (if merge <> None then check_parent_phases scope parents else check_block_phase scope eblk.fam)
    ephase;
  Stmt
    (Extract
       ( expr rounds,
         Some
           {
             eblk;
             eblocks = List.length parents;
             eparents = Some parents;
             eanc = Some (band "ancilla" anc);
             edst = band "syndrome" dst;
             ephase;
             erange = Option.map (member_range merge parents) over;
           } ))
