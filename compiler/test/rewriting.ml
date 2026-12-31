(* The history of a compile (`Rewriting`) accounts for every pass and every line of the artifact, on
   every body of the repository's units and in every form of the Toffoli. *)
open Formalrv_compile

(* The unit table names files from the repository root. *)
let () = Sys.chdir (Filename.dirname (Filename.dirname (Qppm_statevector.repo_path "FormalRV/Audit")))

let of_unit name =
  let file = Progc.elaborate ~reserved_slots:(Progc.reserves_slots name) (Prog.parse_file (Progc.load_prog (Progc.src_of name))) in
  List.iter (fun (body, circ) ->
    match Passes.to_ppm circ with
    | exception Ppmc.Refuse _ -> ()
    | _ -> (
        match Rewriting.of_body circ with
        | _ -> ()
        | exception Rewriting.Differs why -> failwith (name ^ ", " ^ body ^ ": " ^ why)))
    (Progc.bodies file)

let () =
  List.iter (fun form ->
    Pass_select.tof_form := form;
    List.iter of_unit Progc.corpus_units)
    [ TofOff; TofPlain; TofAuto; TofAutoOpen; TofPlainOpen; TofAndOpen ];
  Pass_select.tof_form := TofOff

(* One run by hand: H; CX leaves H's last quarter and the CX's Z quarter to cancel, past the ZX quarter. *)
let () =
  let quiet = Prog.CSeq (CH (Lit 0), CCXg (Lit 0, Lit 1)) in
  match Rewriting.of_body quiet with
  | [ Run { gates; meetings = [ { left = 3; right = 5; past = [ 4 ]; into = None } ]; choices } ] ->
      assert (List.length gates = 2);
      assert (List.map (fun (c : Rewriting.choice) -> c.of_) choices = [ Some 1; Some 2; Some 4; Some 6 ])
  | _ -> failwith "H; CX has another history"
