(* The generator's formulas and checks against the installed instance
   (FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs:
   20,980 primes, W1 = 214, f = 33): its scalar inputs are the formulas' values, and its primes
   pass every check the generator imposes on a new instance. Then Gidney2025Fixed's instance
   (50,064 primes, W1 = 506, f = 35, certified in Lean by `FormalRV/Shor/Witness/RSA2048ResidueL16`):
   the scalar inputs of its two programs, `Gidney2025Fixed.inputs` (top = 3457) and the prime-lane
   program's `Gidney2025FixedLanes.inputs` (top = 8164, 16 lanes), are the formulas' values. *)

open Residue_instance

let require label ok = if not ok then failwith ("residue instance: " ^ label)

let installed =
  {
    m = 1280;
    mx = 1152;
    my = 128;
    w1 = 6;
    big_w1 = 214;
    d = 32;
    cl = 21;
    ell = 21;
    f = 33;
    w3 = 3;
    w3a = 7;
    w3b = 7;
    w4 = 5;
    big_w4 = 5;
    grad_bits = 32;
    top = 1695;
    prime_stride = 32768;
    off_l3a = 31360;
    off_l3b = 16960;
    off_l3c = 13696;
    off_l4 = 31424;
  }

let installed_inputs = "FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs"

let rec find_root dir =
  if Sys.file_exists (Filename.concat dir installed_inputs) then dir
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "residue instance: repository root not found" else find_root parent

let fixed top =
  {
    m = 3033;
    mx = 2028;
    my = 1005;
    w1 = 6;
    big_w1 = 506;
    d = 33;
    cl = 21;
    ell = 21;
    f = 35;
    w3 = 3;
    w3a = 7;
    w3b = 7;
    w4 = 5;
    big_w4 = 5;
    grad_bits = 32;
    top;
    prime_stride = 65536;
    off_l3a = 50048;
    off_l3b = 35648;
    off_l3c = 32384;
    off_l4 = 50112;
  }

let fixed_inputs = "FormalRV/Audit/Gidney2025Fixed/Resource/Inputs/Gidney2025Fixed.inputs"
let lanes_inputs = "FormalRV/Audit/Gidney2025Fixed/Resource/Inputs/Gidney2025FixedLanes.inputs"

(* The scalars of an installed inputs file are the formulas' values at [p] (with [lanes], the
   prime-lane program's); its primes. *)
let check_scalars label path p ?lanes () =
  let kv = read_inputs path in
  let get k = String.trim (List.assoc k kv) in
  let geti k = int_of_string (get k) in
  let n = Z.of_string (get "modN") in
  let ps = parse_int_list (get "Pmod") in
  let np = List.length ps in
  let req k ok = require (label ^ ": " ^ k) ok in
  let rec_top, tanf, tbar = top_and_tables ?lanes p ~primes:np in
  req "the point satisfies its scalar conjuncts" (point_errors p = []);
  req "P" (np = geti "P");
  req "cb" (cb p ~primes:np = geti "cb");
  req "recBase" (rec_base p ~primes:np = geti "recBase");
  req "recTop" (rec_top = geti "recTop");
  req "shT and trunc"
    (Z.numbits n - p.f = geti "shT" && Z.equal (Z.shift_right n (geti "shT")) (Z.of_string (get "trunc")));
  req "Tanf" (Printf.sprintf "bound[%d,0,%d]" tanf (pow2 (tanf_width p) - 1) = get "Tanf");
  req "Tbar" (Printf.sprintf "bound[%d,0,255]" tbar = get "Tbar");
  ps

let () =
  let root = find_root (Sys.getcwd ()) in
  let kv = read_inputs (Filename.concat root installed_inputs) in
  let get k = String.trim (List.assoc k kv) in
  let geti k = int_of_string (get k) and getz k = Z.of_string (get k) in
  let n = getz "modN" and g = getz "baseG" and h = getz "baseH" in
  let ps = parse_int_list (get "Pmod") in
  let np = List.length ps in
  require "the point satisfies its scalar conjuncts" (point_errors installed = []);
  require "P" (np = geti "P");
  require "cb" (cb installed ~primes:np = geti "cb");
  require "recBase" (rec_base installed ~primes:np = geti "recBase");
  require "recTop" (rec_top installed ~primes:np = geti "recTop");
  require "shT and trunc"
    (Z.numbits n - installed.f = geti "shT" && Z.equal (Z.shift_right n (geti "shT")) (getz "trunc"));
  require "Tanf"
    (Printf.sprintf "bound[%d,0,%d]" (tanf_length installed ~primes:np) (pow2 (tanf_width installed) - 1)
    = get "Tanf");
  require "Tbar" (Printf.sprintf "bound[%d,0,255]" (tbar_length installed ~primes:np) = get "Tbar");
  require "Pm1" (parse_int_list (get "Pm1") = List.map (fun p -> p - 1) ps);
  (* The certificates: Chunk00's first entry, and one for every installed prime. *)
  require "first certificate"
    (certificate 1048583 = Some { p = 1048583; root = 5; fs = [ 2; 29; 101; 179 ]; ds = [ 2; 29; 101; 179 ] });
  let certs =
    List.map
      (fun p ->
        match certificate p with Some c -> c | None -> failwith (Printf.sprintf "no certificate for %d" p))
      ps
  in
  require "each root generates" (List.for_all (fun c -> powmod c.root (c.p - 1) c.p = 1) certs);
  (* The windowed condition, the product bound and the deviation. *)
  let rows = window_rows installed ~n ~g ~h in
  require "no installed prime divides a window product" (window_failures rows certs = []);
  let l = product certs in
  require "L >= N^214" (covers ~n ~big_w1:214 l);
  require "2^33 |L bmod N| < N" (deviation_ok ~f:33 ~n l);
  require "not 2^36" (not (deviation_ok ~f:36 ~n l));
  (* The window products: row 0 is g's first six bits, the last row h's top two. *)
  require "row 0" (Z.equal rows.(0).(1) g && Z.equal rows.(0).(2) (Z.erem (Z.mul g g) n));
  require "first h row" (Z.equal rows.(192).(1) h);
  require "last row's padding" (Z.equal rows.(213).(4) Z.one);
  (* Gidney2025Fixed's instance, for its two programs *)
  let ps_fixed = check_scalars "Gidney2025Fixed" (Filename.concat root fixed_inputs) (fixed 3457) () in
  let ps_lanes =
    check_scalars "Gidney2025FixedLanes" (Filename.concat root lanes_inputs) (fixed 8164) ~lanes:16 ()
  in
  require "the two programs share the residue system" (ps_fixed = ps_lanes);
  require "50,064 primes, 16 lanes of 3,129" (List.length ps_fixed = 50064 && 50064 mod 16 = 0);
  print_endline "residue instance: the installed instances' scalars and primes reproduced"
