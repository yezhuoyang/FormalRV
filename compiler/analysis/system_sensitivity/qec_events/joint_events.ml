(* The events that join blocks: merges, native surgery, cat-state measurements and rotations.  A merge and its
   extraction form one event on the merged blocks, lasting its rounds.  Each is named `kind:CODE[/PHASE]:ROUNDS` after
   the code of its blocks. *)

open Formalrv_compile
open Event_index
open Event_services
open Qec_ast
open Unit_scope

let gate kind code phase rounds =
  Printf.sprintf "%s:%s%s:%d" kind code (match phase with Some p -> "/" ^ p | None -> "") rounds

let emit (u : Unit_scope.t) = Event_log.emit u.log

(* ---- A merge and its family of members *)

(* whether the mask selects a member; a mask that is not available selects every member *)
let selected u s (f : fan) : bool =
  match symbolic u s f.fmask with
  | mask -> natural "fan mask" mask <> 0
  | exception Withheld _ ->
      u.envelopes <- u.envelopes + 1;
      true

(* The cells of the host input that select a member, which no event writes; one at an unavailable address orders
   nothing. *)
let input_cell u s (f : fan) k : int option =
  match f.fsrc with
  | Some first when f.finput -> (
      match symbolic u s (Gexpr.Add (first, Gexpr.Lit k)) with
      | cell -> Some (Unit_records.source_cell u.records Qppm_ast.C ~index:(Gexpr.Lit 0) cell)
      | exception Withheld _ -> None)
  | _ -> None

(* the wires of the selected members, and the input cells that select them *)
let members u s (f : fan) : int list * int list =
  let lo = plain u s "fan bound" f.flo and hi = plain u s "fan bound" f.fhi in
  let wires = ref [] and inputs = ref [] in
  for v = lo to hi - 1 do
    let at = { s with env = (f.fbinder, Known (const v)) :: s.env } in
    if selected u at f then begin
      wires := wire u at f.ffactor :: !wires;
      if f.finput && f.fsrc <> None && u.wide_inputs then begin
        if !inputs = [] then inputs := [ Unit_records.intern u.records All_sources ]
      end
      else Option.iter (fun cell -> inputs := cell :: !inputs) (input_cell u at f (v - lo))
    end
  done;
  (List.rev !wires, List.rev !inputs)

let open_merge u s (target : ltarget) (m : merged_blk) : unit =
  let members, inputs = match m.mfan with Some f -> members u s f | None -> ([], []) in
  let member = match m.mfan with Some f -> [ f.ffactor ] | None -> [] in
  let joint =
    {
      name = m.mname;
      wires = List.map (wire u s) target @ members;
      joint_reads = factor_reads u s target @ inputs;
      outcome = band u s m.mout;
      code = joint_code u (target @ member);
    }
  in
  s.joints := joint :: !(s.joints)

(* ---- Rounds, and the end of a joint operation *)

let find s name = List.find_opt (fun m -> m.name = name) !(s.joints)
let close s name = s.joints := List.filter (fun m -> m.name <> name) !(s.joints)

(* the rounds of an open merge or surgery: they write its outcome and their syndromes *)
let rounds_of u s (m : joint) ~phase ~rounds syndromes : unit =
  emit u (gate "merge" m.code phase rounds) ~quantum:m.wires ~reads:(m.joint_reads @ s.reads)
    ~writes:(written u s [ (CRec, m.outcome); (CSyn, syndromes) ] m.wires)

let extract u s rounds (site : extract_site) : unit =
  let rounds = Unit_scope.rounds u s rounds and syndromes = band u s site.edst in
  match find s site.eblk.fam with
  | Some m -> rounds_of u s m ~phase:site.ephase ~rounds syndromes
  | None ->
      let w = wire u s { (whole_block site.eblk.fam site.eblk.blk) with logical = site.eblk.log } in
      emit u
        (gate "extract" (code_of u site.eblk.fam) site.ephase rounds)
        ~quantum:[ w ] ~reads:s.reads
        ~writes:(written u s [ (CSyn, syndromes) ] [ w ])

let split s (name : string) : unit =
  if find s name = None then refuse "split of %s, which is not open" name;
  close s name

(* ---- Native surgery of a multi-logical code: `surgery` opens it on its products' blocks and the blocks it names
   (whole blocks), `extract surgery` is its rounds, timed as a merge's extract, and `split` closes it: its readout writes
   the split's band and takes no time at this layer, as a merge's split does. *)

let joined_wires u s (factors : ltarget) blocks : int list =
  let wires =
    List.map (wire u s) (factors @ List.map (fun (family, block) -> whole_block family block) blocks)
  in
  List.sort_uniq compare wires

let open_surgery u s ~name ~products ~blocks ~outcome : unit =
  let factors = List.concat products in
  let joint =
    {
      name;
      wires = joined_wires u s factors blocks;
      joint_reads = factor_reads u s factors;
      outcome = band u s outcome;
      code = joint_code u factors;
    }
  in
  s.joints := joint :: !(s.joints)

let extract_surgery u s name rounds syndromes : unit =
  let rounds = Unit_scope.rounds u s rounds and syndromes = band u s syndromes in
  match find s name with
  | Some m -> rounds_of u s m ~phase:None ~rounds syndromes
  | None -> refuse "extract surgery of %s, which is not open" name

let split_surgery u s name readout : unit =
  match find s name with
  | None -> refuse "split of %s, which is not open" name
  | Some m ->
      let writes = written u s [ (CRec, band u s readout) ] m.wires in
      emit u "split" ~quantum:m.wires ~reads:s.reads ~writes;
      close s name

(* ---- Without a split *)

(* A cat-state measurement holds its block for its cycles, one syndrome round of the block each, and writes its outcome
   bits: timed as a merge's extraction of that many rounds. *)
let cat_measure u s ~products ~blocks ~rounds ~outcome : unit =
  let factors = List.concat products in
  let wires = joined_wires u s factors blocks in
  let rounds = Unit_scope.rounds u s rounds and outcome = band u s outcome in
  emit u
    (gate "merge" (joint_code u factors) None rounds)
    ~quantum:wires
    ~reads:(factor_reads u s factors @ s.reads)
    ~writes:(written u s [ (CRec, outcome) ] wires)

(* A parametric rotation consumes its declared T states one at a time: each is injected by a merge of its rounds with the
   axis blocks and decoded before the next, as synthesis is adaptive. *)
let rotation u s ~axis ~rounds ~states : unit =
  let wires = List.map (wire u s) axis and reads = factor_reads u s axis @ s.reads in
  let rounds = Unit_scope.rounds u s rounds and code = joint_code u axis in
  let before = ref [] in
  for _ = 1 to plain u s "rotation T count" states do
    let state = anc_wire s.frame (allocate s) in
    emit u "magic:T" ~quantum:[ state ] ~reads ~writes:[];
    let outcome = Unit_records.fresh u.records in
    let settled = Unit_records.fresh u.records in
    emit u (gate "merge" code None rounds) ~quantum:(wires @ [ state ]) ~reads:(!before @ reads)
      ~writes:[ outcome ];
    emit u (Printf.sprintf "decode:%d" rounds) ~quantum:[] ~reads:[ outcome ] ~writes:[ settled ];
    before := [ settled ]
  done
