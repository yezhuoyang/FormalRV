(* The longest path of a planned stage and what its report says of the walk. *)

open Layer_messages

(* [local_ticks]: the summed lifetime of the wires private to their unit (the fresh PPM qubits; the logical
   ancilla blocks of a QEC program). *)
type result = {
  ticks : int;
  counts : (string * Z.t) list;
  local_ticks : Z.t;
  json : Yojson.Safe.t;
  plan : Walk_costs.execution_plan;
}

let summary (lp : Unit_forms.t) extra =
  `Assoc
    ([
       ("unit_forms", `Int (Hashtbl.length lp.forms));
       ("unit_instances", `Int (Hashtbl.length lp.instances));
       ("unit_applications_computed", `Int lp.applied);
       ("memo_hits", `Int lp.memo_hits);
       ("certificates_checked", `Int lp.checked);
       ("certificates", `Int (Hashtbl.length lp.certificates));
       ("longest_unit_alone_ticks", `Int lp.d_max);
     ]
    @ extra)

(* Walk a planned stage; [name] names a service number in the counts, and [also] gives the summary fields that
   need the counts. A plan refused because a gadget calls itself between two uses of a record of its frame
   (Frame_checks.check_frames) is refused in the layer's words: [record] names a record of a frame, and
   [statements] gives the statements of a run of statements, where the stage was planned here (a plan loaded
   from a file has the runs' labels only). *)
let run ?record ?statements ?(also = fun _ -> []) lp (planned : Stage_plan.t) ~name =
  let ticks, counts =
    try Longest_path.run lp planned.p_plan
    with Frame_checks.Frame_crossed c -> fail (Frame_checks.crossing_text ?record ?statements c)
  in
  let counts, local_ticks = Unit_forms.split_local counts in
  let counts = List.map (fun (service, n) -> (name service, n)) counts in
  let also = also counts in
  { ticks; counts; local_ticks; plan = planned.p_plan; json = summary lp (planned.p_extra @ also) }
