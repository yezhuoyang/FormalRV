(* The stored witnesses are what the emitter writes: each folder of FormalRV/Shor/Witness is generated again from the
   certificates in its chunks and the parameter point in its headers, and every file is compared byte for byte.  Also,
   what the emitter refuses. *)

open Residue_system

let witnesses = Test_support.repo "FormalRV/Shor/Witness"
let instance = Test_support.repo "FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs"
let failures = ref 0

let check name holds =
  if not holds then begin
    incr failures;
    Printf.printf "FAIL %s\n" name
  end

let read path = In_channel.with_open_bin path In_channel.input_all

(* `  (p, a, [2, 2, 5], [2, 5]),`, as the emitter reads it: `p a [2,2,5] [2,5]` *)
let certificates (chunk : string) : certificate list =
  let certificate line =
    Scanf.sscanf_opt line "  (%d, %d, [%[^]]], [%[^]]])" (fun prime root factors distinct ->
        let list numbers = Printf.sprintf "[%s]" (String.concat "" (String.split_on_char ' ' numbers)) in
        { prime; root; factors = list factors; distinct = list distinct })
  in
  List.filter_map certificate (String.split_on_char '\n' chunk)

(* the source and the point that the header of a chunk states *)
let header (chunk : string) : string * point =
  let from = String.index chunk '!' in
  let lines = String.split_on_char '\n' (String.sub chunk from 900) in
  let text = String.concat " " (List.filteri (fun i _ -> i >= 3 && i <= 6) lines) in
  Scanf.sscanf text
    "%s@: %d primes, the instance at W1 = %d windows of w1 = %d bits, mx = %d, m = %d, f = %d. Each entry is \
     `(p, a, fs, ds)`: a %d-bit" (fun source _ windows w1 mx m f ell ->
      (source, { w1; windows; mx; m; f; ell }))

let stored_witness name =
  let folder = Filename.concat witnesses name in
  let files = List.sort compare (Array.to_list (Sys.readdir folder)) in
  let chunks = List.filter (String.starts_with ~prefix:"Chunk") files in
  let texts = List.map (fun file -> read (Filename.concat folder file)) chunks in
  let source, point = header (List.hd texts) in
  let chunk = List.length (certificates (List.hd texts)) in
  let system =
    make ~name ~source ~chunk point ~modulus:(read_modulus instance) (List.concat_map certificates texts)
  in
  let modules = List.map (fun (file, text) -> (file ^ ".lean", text)) (Residue_lean.modules system) in
  check (name ^ ": the same files") (List.sort compare (List.map fst modules) = files);
  List.iter
    (fun (file, text) ->
      let path = Filename.concat folder file in
      check (name ^ "/" ^ file) (Sys.file_exists path && read path = text))
    modules

(* 5 * 7 * 11 covers 15^2, and 385 = 10 mod 15 is 5 from a multiple of 15 *)
let small primes f =
  let certificate prime = { prime; root = 2; factors = "[2]"; distinct = "[2]" } in
  let point = { w1 = 2; windows = 2; mx = 2; m = 4; f; ell = 4 } in
  make ~name:"Small" ~source:"test" ~chunk:2 point ~modulus:(Z.of_int 15) (List.map certificate primes)

let refuses name message build =
  check name (match build () with _ -> false | exception Refused m -> m = message)

let () =
  List.iter stored_witness [ "RSA2048Residue"; "RSA2048ResidueAB"; "RSA2048ResidueL16" ];
  check "three primes in chunks of two"
    (List.map fst (Residue_lean.modules (small [ 5; 7; 11 ] 1))
    = [ "Chunk000"; "Chunk001"; "Primes"; "Distinct"; "Multipliers"; "Logs" ]);
  refuses "primes out of order" "certificates not strictly ascending" (fun () -> small [ 7; 5; 11 ] 1);
  refuses "a prime twice" "certificates not strictly ascending" (fun () -> small [ 5; 7; 7; 11 ] 1);
  refuses "a prime of too many bits" "a prime is outside [2, 2^4]" (fun () -> small [ 5; 7; 17 ] 1);
  refuses "too few primes" "the product is below N^W1" (fun () -> small [ 5; 7 ] 1);
  refuses "too large a deviation" "the product misses the deviation bound" (fun () -> small [ 5; 7; 11 ] 2);
  if !failures > 0 then exit 1;
  print_endline "residue Lean cases: all passed"
