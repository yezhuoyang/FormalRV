(* `lp_surgery certify`: the checks of a window on what a `.qec` file declares, one part (`--part NAME`) or every
   system with the file's surgery statements (`--systems`). *)
open Qec_ast

(* the file as a program, when it is one, and its surgery declarations *)
let read path =
  let text = Artifact_io.read_file path in
  match Qec_text_input.parse text with
  | program -> (Some program, program.fsurgery)
  | exception _ -> (None, snd (Qec_text_input.parse_catalog text))

(* the file's surgery statements against their systems (A-T1 to A-T6): whether they pass, and the verdict *)
let statements = function
  | None -> (true, "not checked: the file declares no program")
  | Some program -> (
      match Qec_surgery_certificate.validate program with
      | Ok () -> (true, Surgery_request.admitted)
      | Error m -> (false, "refused: " ^ m))

let slots (system : surgery_system) =
  List.fold_left (fun slots -> function SrSlot (_, past, _) -> max slots past | _ -> slots) 0 system.srows

(* one system: the certificate and, unless [certificate_only], the obligations of its whole window, the slots'
   blocks side by side and the bridges as ancilla; whether it is accepted *)
let system (request : Surgery_request.t) ~certificate_only ~admit parts (y : surgery_system) =
  let code = request.code and slots = slots y and name = y.sname in
  let admission = admit y in
  let figures = Printf.sprintf "\"products\": %d, \"slots\": %d, \"bridge_qubits\": %d" in
  let figures = figures y.smeasures slots y.sbridges in
  if certificate_only then begin
    Printf.printf "{\"part\": \"%s\", \"admission_certificate\": \"%s\", %s}\n" name
      (String.escaped admission) figures;
    admission = Surgery_request.admitted
  end
  else begin
    let joint_code, joint_part =
      Joint_part.of_window (Array.make slots code) { parts; system = y; bridges = y.sbridges; extra = [] }
    in
    let report =
      Lp_surgery.certify ~blocks:slots ~d:request.distance request.canonical joint_code joint_part
    in
    Surgery_report.print ~name ~code ~admission ~figures report;
    Surgery_report.accepts ~admission report
  end

let systems (request : Surgery_request.t) path =
  let program, declarations = read path in
  let parts = List.filter_map (function SPart p -> Some p | _ -> None) declarations in
  let systems = List.filter_map (function SSystem y -> Some y | _ -> None) declarations in
  if systems = [] then failwith ("no system in " ^ path);
  List.iter
    (fun (p : surgery_part) ->
      if p.pcode <> request.code.name then
        failwith (Printf.sprintf "part %s is on code %s, not %s" p.pname p.pcode request.code.name))
    parts;
  let statements_pass, statements = statements program in
  Printf.printf "{\n\"statements_certificate\": \"%s\",\n\"systems\": [\n" (String.escaped statements);
  let admit = Surgery_request.admit_system request parts in
  let certificate_only = Surgery_request.flag request "--certificate-only" in
  let accepted =
    List.mapi
      (fun i y ->
        if i > 0 then print_string ",\n";
        system request ~certificate_only ~admit parts y)
      systems
  in
  print_string "]\n}\n";
  statements_pass && List.for_all Fun.id accepted

let part (request : Surgery_request.t) path =
  let _, declarations = read path in
  let name =
    match Surgery_request.option request "--part" with
    | Some name -> name
    | None -> failwith "--part NAME or --systems is required"
  in
  let declared = function SPart p when p.pname = name -> Some p | _ -> None in
  let part =
    match List.find_map declared declarations with
    | Some part -> part
    | None -> failwith ("no part " ^ name ^ " in " ^ path)
  in
  let admission = Surgery_request.admit_part request part in
  let report = Lp_surgery.certify ~d:request.distance request.canonical request.code part in
  Surgery_report.print ~name ~code:request.code ~admission report;
  Surgery_report.accepts ~admission report

let run (request : Surgery_request.t) =
  let path =
    match List.find_opt (fun a -> Filename.check_suffix a ".qec") request.arguments with
    | Some path -> path
    | None -> failwith "FILE.qec is required"
  in
  if Surgery_request.flag request "--systems" then systems request path else part request path
