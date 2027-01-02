(* emit_residue_lean CERTS POINT WITNESS.inputs ROOT NAME [--chunk K] [--source TOOL]

   Writes the Lean witness of a residue system computed by gen_residue_instance (or by TOOL, the name that the generated
   headers give as the system's source): the folder ROOT/FormalRV/Shor/Witness/NAME/ with the modules that [Residue_lean]
   lists, K Lucas certificates (500) in each ChunkNNN.

   CERTS is gen_residue_instance's certs.txt (`p a [fs] [ds]` per line, ascending), POINT its point file, WITNESS the
   inputs file that names N, g, h and d (RSA2048 and RSA2048BaseH state them). *)

let usage = "usage: CERTS POINT WITNESS.inputs ROOT NAME [--chunk K] [--source TOOL]"

let rec make_folder (path : string) : unit =
  if not (Sys.file_exists path) then begin
    make_folder (Filename.dirname path);
    Sys.mkdir path 0o755
  end

let write ~chunk ~source ~certificates ~point ~witness ~root ~name : unit =
  let point = Residue_system.read_point point in
  let modulus = Residue_system.read_modulus witness in
  let system =
    Residue_system.make ~name ~source ~chunk point ~modulus (Residue_system.read_certificates certificates)
  in
  let folder = Filename.concat root ("FormalRV/Shor/Witness/" ^ name) in
  make_folder folder;
  List.iter
    (fun (module_name, text) ->
      let path = Filename.concat folder (module_name ^ ".lean") in
      Out_channel.with_open_bin path (fun channel -> output_string channel text))
    (Residue_lean.modules system);
  Printf.printf "wrote %s: %d chunks of at most %d certificates, Primes, Distinct, Multipliers, Logs\n" folder
    (Array.length system.chunks) chunk

let () =
  let rec run ~chunk ~source files = function
    | "--chunk" :: k :: rest -> run ~chunk:(int_of_string k) ~source files rest
    | "--source" :: tool :: rest -> run ~chunk ~source:tool files rest
    | file :: rest -> run ~chunk ~source (file :: files) rest
    | [] -> (
        match List.rev files with
        | [ certificates; point; witness; root; name ] ->
            write ~chunk ~source ~certificates ~point ~witness ~root ~name
        | _ -> raise (Residue_system.Refused usage))
  in
  try run ~chunk:500 ~source:"gen_residue_instance" [] (List.tl (Array.to_list Sys.argv))
  with Residue_system.Refused m ->
    prerr_endline ("emit_residue_lean: " ^ m);
    exit 2
