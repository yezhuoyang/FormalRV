(* alicebob_instance_cases exporter emitter

   Runs `export_alicebob_instance` (EXPORTER) with the installed instance's swap and checks what it
   writes against `FormalRV/Audit/AliceBob/Resource/Inputs/Instance`:
     - instance.inputs and spec.args are the installed `rsa2048.inputs` and `spec.args`, byte for
       byte;
     - point.txt binds the keys a point file of `compiler/analysis/residue_instance` has, with the
       values of spec.args and the table offsets of instance.inputs, and the scalars of
       instance.inputs are `Residue_instance`'s formulas at that point where AliceBob.prog's
       records are Gidney2025.prog's (`P`, `shT`, `trunc`, the bounds of `Tanf` and `Tbar`);
     - certs.txt has one certificate for each prime of `Pmod`, in order, and each is the
       certificate `Residue_instance.certificate` computes.
   Then runs `emit_residue_lean` (EMITTER) on certs.txt and point.txt: the Lean witness it writes is
   the installed `FormalRV/Shor/Witness/RSA2048ResidueAB`, file for file and byte for byte, and its
   bounds are those of 20-bit primes.
   Last, the Lean point: `params` of `FormalRV/Audit/AliceBob/Semantic/Validation/PointTables.lean`
   states every binding of spec.args and every scalar of instance.inputs, `dim` two pools of 2^64
   above `recTop`, and `modN`, `baseH`, `ehLogD` as the constants of `FormalRV/Shor/Witness` whose
   literals (Gidney2025's `PaperPointRequires`) are the ones of instance.inputs. *)

open Residue_instance
open Test_support

let require label ok = if not ok then failwith ("alicebob instance: " ^ label)
let base_inputs = "FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs"
let installed_dir = "FormalRV/Audit/AliceBob/Resource/Inputs/Instance"
let witness_name = "RSA2048ResidueAB"
let witness_dir = "FormalRV/Shor/Witness/" ^ witness_name

(* the swap of the installed instance (its README) *)
let swap = [ 623269; 715259; 900671; 971357 ]

let rec find_root dir =
  if Sys.file_exists (Filename.concat dir base_inputs) then dir
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "alicebob instance: repository root not found" else find_root parent

let read_file path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let run label words =
  let log = Filename.temp_file "alicebob_instance" ".log" in
  let code, text = run_program ~log (List.hd words) (List.tl words) in
  Sys.remove log;
  require (label ^ " exits with 0" ^ if code = 0 then "" else ": " ^ text) (code = 0)

let () =
  let exporter, emitter =
    match Array.to_list Sys.argv with
    | [ _; a; b ] -> (a, b)
    | _ -> failwith "usage: alicebob_instance_cases EXPORTER EMITTER"
  in
  let root = find_root (Sys.getcwd ()) in
  let at rel = Filename.concat root rel in
  let dir =
    let d = Filename.temp_file "alicebob_instance" "" in
    Sys.remove d;
    Sys.mkdir d 0o755;
    d
  in
  let out = Filename.concat dir "out" in
  run "the exporter" ([ exporter; at base_inputs; out; "--apply-swap" ] @ List.map string_of_int swap);
  let written name = read_file (Filename.concat out name) in
  (* the installed files *)
  require "instance.inputs is the installed rsa2048.inputs"
    (written "instance.inputs" = read_file (at (Filename.concat installed_dir "rsa2048.inputs")));
  require "spec.args is the installed spec.args"
    (written "spec.args" = read_file (at (Filename.concat installed_dir "spec.args")));
  (* the point file *)
  let point = read_inputs (Filename.concat out "point.txt") in
  let keys =
    [
      "m";
      "mx";
      "my";
      "w1";
      "W1";
      "D";
      "cl";
      "ell";
      "f";
      "w3";
      "W3a";
      "W3b";
      "w4";
      "W4";
      "gradBits";
      "top";
      "primeStride";
      "offL3a";
      "offL3b";
      "offL3c";
      "offL4";
    ]
  in
  require "point.txt binds the keys of a point file, in order" (List.map fst point = keys);
  let pv k = int_of_string (String.trim (List.assoc k point)) in
  let spec =
    String.split_on_char ' ' (String.trim (written "spec.args"))
    |> List.filter_map (fun word ->
           match String.split_on_char '=' word with [ k; v ] -> Some (k, int_of_string v) | _ -> None)
  in
  require "spec.args has 25 bindings" (List.length spec = 25);
  List.iter
    (fun (k, v) -> if List.mem k keys then require ("point.txt and spec.args agree on " ^ k) (pv k = v))
    spec;
  List.iter
    (fun k -> require ("spec.args binds " ^ k) (List.mem_assoc k spec))
    [ "m"; "mx"; "my"; "w1"; "W1"; "D"; "cl"; "ell"; "f"; "w3"; "W3a"; "W3b"; "w4"; "W4"; "gradBits"; "top" ];
  let inputs = read_inputs (Filename.concat out "instance.inputs") in
  let iv k = String.trim (List.assoc k inputs) in
  List.iter
    (fun k -> require ("point.txt and instance.inputs agree on " ^ k) (pv k = int_of_string (iv k)))
    [ "primeStride"; "offL3a"; "offL3b"; "offL3c"; "offL4" ];
  require "the paper's point: 20-bit primes, n_e = 1280, w1 = 6, w3 = 3, w4 = 5, kappa = 33"
    (pv "ell" = 20
    && pv "cl" = 20
    && pv "m" = 1280
    && pv "w1" = 6
    && pv "w3" = 3
    && pv "w4" = 5
    && pv "f" = 33
    && pv "W1" = 214
    && pv "mx" = 1152
    && pv "my" = 128
    && pv "D" = 31);
  require "AliceBob.prog's clauses 6 and 9 hold with equality: W3a*w3 = cl + 1, ell = W4*w4"
    (pv "W3a" * pv "w3" = pv "cl" + 1 && pv "ell" = pv "W4" * pv "w4");
  let p =
    {
      m = pv "m";
      mx = pv "mx";
      my = pv "my";
      w1 = pv "w1";
      big_w1 = pv "W1";
      d = pv "D";
      cl = pv "cl";
      ell = pv "ell";
      f = pv "f";
      w3 = pv "w3";
      w3a = pv "W3a";
      w3b = pv "W3b";
      w4 = pv "w4";
      big_w4 = pv "W4";
      grad_bits = pv "gradBits";
      top = pv "top";
      prime_stride = pv "primeStride";
      off_l3a = pv "offL3a";
      off_l3b = pv "offL3b";
      off_l3c = pv "offL3c";
      off_l4 = pv "offL4";
    }
  in
  let primes = parse_int_list (iv "Pmod") in
  let np = List.length primes in
  let n = Z.of_string (iv "modN") in
  require "P is the paper's 22,658" (np = 22658 && int_of_string (iv "P") = np);
  require "shT and trunc"
    (Z.numbits n - p.f = int_of_string (iv "shT")
    && Z.equal (Z.shift_right n (int_of_string (iv "shT"))) (Z.of_string (iv "trunc")));
  require "Tanf"
    (Printf.sprintf "bound[%d,0,%d]" (tanf_length p ~primes:np) (pow2 (tanf_width p) - 1) = iv "Tanf");
  require "Tbar" (Printf.sprintf "bound[%d,0,255]" (tbar_length p ~primes:np) = iv "Tbar");
  (* the certificates *)
  let lines = String.split_on_char '\n' (String.trim (written "certs.txt")) in
  require "one certificate a prime" (List.length lines = np);
  List.iter2
    (fun line q ->
      match certificate q with
      | None -> failwith (Printf.sprintf "alicebob instance: no certificate for %d" q)
      | Some c ->
          require
            (Printf.sprintf "the certificate of %d" q)
            (line = Printf.sprintf "%d %d %s %s" c.p c.root (int_list c.fs) (int_list c.ds)))
    lines primes;
  require "every prime has 20 bits" (List.for_all (fun q -> pow2 19 < q && q <= pow2 20) primes);
  let l = List.fold_left (fun acc q -> Z.mul acc (Z.of_int q)) Z.one primes in
  require "L >= N^214" (covers ~n ~big_w1:214 l);
  require "2^33 |L bmod N| < N" (deviation_ok ~f:33 ~n l);
  (* the Lean witness *)
  let lean_root = Filename.concat dir "lean" in
  run "the emitter"
    [
      emitter;
      Filename.concat out "certs.txt";
      Filename.concat out "point.txt";
      at base_inputs;
      lean_root;
      witness_name;
      "--chunk";
      "500";
      "--source";
      "export_alicebob_instance";
    ];
  let emitted = Filename.concat lean_root witness_dir in
  let files d = Sys.readdir d |> Array.to_list |> List.sort compare in
  let names = files emitted in
  require "46 chunks of at most 500 certificates and four modules" (List.length names = 50);
  require "the installed witness has the emitted files" (files (at witness_dir) = names);
  List.iter
    (fun name ->
      require
        ("the installed " ^ name ^ " is the emitted one")
        (read_file (Filename.concat emitted name) = read_file (Filename.concat (at witness_dir) name)))
    names;
  let primes_module = read_file (Filename.concat emitted "Primes.lean") in
  require "the witness states the bounds of 20-bit primes"
    (contains primes_module "2 ≤ primes.getD i 0 ∧ primes.getD i 0 - 1 < 2 ^ 20 ∧ primes.getD i 0 ≤ 2 ^ 20"
    && not (contains primes_module "2 ^ 21"));
  require "the witness names its source"
    (contains primes_module "from the residue system of\nexport_alicebob_instance: 22658 primes");
  (* the Lean point *)
  let lean_point = read_file (at "FormalRV/Audit/AliceBob/Semantic/Validation/PointTables.lean") in
  let states k v = contains lean_point (Printf.sprintf "(\"%s\", %s)" k v) in
  List.iter
    (fun (k, v) -> require ("PointTables.params states spec.args's " ^ k) (states k (string_of_int v)))
    spec;
  List.iter
    (fun k -> require ("PointTables.params states instance.inputs's " ^ k) (states k (iv k)))
    [
      "P";
      "trunc";
      "recTop";
      "recBase";
      "cb";
      "primeStride";
      "offL1";
      "offL3a";
      "offL3b";
      "offL3c";
      "offL4";
      "shT";
      "baseG";
    ];
  require "PointTables.params states dim = recTop + 2 * 2^64 + 1"
    (states "dim" Z.(to_string (of_string (iv "recTop") + shift_left one 65 + one)));
  let stated = read_file (at "FormalRV/Audit/Gidney2025/Semantic/Validation/PaperPointRequires.lean") in
  List.iter
    (fun (k, constant) ->
      require ("PointTables.params binds " ^ k ^ " to " ^ constant) (states k constant);
      require
        ("the literal of " ^ constant ^ " is instance.inputs's " ^ k)
        (contains stated (constant ^ " =\n    " ^ iv k ^ "\n")
        || contains stated (constant ^ " =\n    " ^ iv k ^ " ")))
    [
      ("modN", "FormalRV.Shor.Witness.RSA2048.N");
      ("baseH", "FormalRV.Shor.Witness.RSA2048Residue.baseH");
      ("ehLogD", "FormalRV.Shor.Witness.RSA2048.ehD");
    ];
  let rec remove path =
    if Sys.is_directory path then begin
      Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
      Sys.rmdir path
    end
    else Sys.remove path
  in
  remove dir;
  print_endline
    "alicebob instance: the installed inputs, point, certificates and Lean witness reproduced; the Lean \
     point states the instance"
