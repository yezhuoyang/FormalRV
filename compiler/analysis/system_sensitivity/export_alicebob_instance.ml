(* export_alicebob_instance WITNESS.inputs OUT_DIR [--seed S] [--apply-swap OUT1 OUT2 IN1 IN2]

   The RSA-2048 instance of `FormalRV/Audit/AliceBob/AliceBob.prog` at the paper's point
   (arXiv:2610.37839v1, Table `tab:algo_parameter_value`): 22,658 primes of 20 bits, n_e = 1280,
   w1 = 6, w3 = 3, w4 = 5, kappa = 33.  N, g, h = g^-d and d are read from WITNESS.inputs, an
   installed instance of Gidney 2025's program (`compiler/analysis/residue_instance`), whose
   conditions on a residue system are the ones checked here: every prime certified by a Lucas
   certificate, none dividing a window product, L >= N^W1 and 2^kappa |L bmod N| < N.

   The set is the 22,658 smallest such primes above 2^19 (the paper's count is that of the
   smallest 20-bit primes whose product reaches 2^438272), then one double swap for the last
   condition, found by `Residue_instance.search_swap` or given by `--apply-swap`.

   Writes OUT_DIR/instance.inputs (the VM's --inputs: the scalars, `Pmod`, `Pm1`, the bounds of
   `Tanf` and `Tbar`), OUT_DIR/certs.txt (one `p a fs ds` line per prime, ascending),
   OUT_DIR/spec.args (the registers and widths the stages are specialised at) and OUT_DIR/point.txt
   (the point, one `key=value` per line: the POINT of `emit_residue_lean`, which writes the Lean
   witness of the residue system from it and certs.txt).  The
   record scalars are those of AliceBob.prog, whose record bands are Gidney2025.prog's: an exponent
   reduction writes (D - cl)(2 cl - 1) records at the start of a band of (D - cl)(D + cl - 2). *)

open Residue_instance

let die fmt =
  Printf.ksprintf
    (fun s ->
      prerr_endline ("export_alicebob_instance: " ^ s);
      exit 2)
    fmt

let log fmt = Printf.ksprintf (fun s -> Printf.eprintf "[%.0fs] %s\n%!" (Sys.time ()) s) fmt

(* The point: the paper's parameters and the layout of the registers they give, in the names of
   Gidney2025.prog's header.  The reduced exponent has ell bits and D = ell + ceil(log2 n_e). *)
let point =
  let i = Alicebob_model.rsa_2048 in
  let ell = i.Alicebob_model.ell and f = i.Alicebob_model.kappa in
  let m = i.Alicebob_model.n_e
  and w1 = i.Alicebob_model.w1
  and w3 = i.Alicebob_model.w3
  and w4 = i.Alicebob_model.w4 in
  let d = ell + Alicebob_model.ceil_log2 m in
  let big_w1 = Alicebob_model.ceil_div m w1 and w3a = Alicebob_model.ceil_div ell w3 in
  let big_w4 = Alicebob_model.ceil_div ell w4 in
  let dlog = m in
  let acc = dlog + (3 * (d + 2)) in
  let res = acc + (3 * (f + 2)) in
  let help = res + (3 * (ell + 2)) in
  let addr = help + (3 * (ell + 2)) in
  let pp = addr + (2 * w3) in
  let off_l3c = big_w1 * pow2 w1 in
  let off_l3b = off_l3c + (((w3a * w3a) + 2) * pow2 (2 * w3)) in
  let off_l3a = off_l3b + (4 * w3a * w3a * pow2 (2 * w3)) in
  let off_l4 = off_l3a + pow2 (2 * w3) in
  {
    m;
    mx = 1152;
    my = 128;
    w1;
    big_w1;
    d;
    cl = ell;
    ell;
    f;
    w3;
    w3a;
    w3b = w3a;
    w4;
    big_w4;
    grad_bits = 25;
    top = pp + pow2 (2 * w3);
    prime_stride = 32768;
    off_l3a;
    off_l3b;
    off_l3c;
    off_l4;
  }

(* the registers and widths the stages are specialised at, in the order of a `spec.args` file *)
let specialization =
  let p = point in
  let dlog = p.m in
  let acc = dlog + (3 * (p.d + 2)) in
  let res = acc + (3 * (p.f + 2)) in
  let help = res + (3 * (p.ell + 2)) in
  let addr = help + (3 * (p.ell + 2)) in
  [
    ("expBase", 0);
    ("m", p.m);
    ("top", p.top);
    ("accBase", acc);
    ("dlogBase", dlog);
    ("resBase", res);
    ("helpBase", help);
    ("addrBase", addr);
    ("ppBase", addr + (2 * p.w3));
    ("gradBase", dlog);
    ("maskBits", 28);
    ("gradBits", p.grad_bits);
    ("D", p.d);
    ("f", p.f);
    ("w1", p.w1);
    ("W1", p.big_w1);
    ("w3", p.w3);
    ("W3a", p.w3a);
    ("W3b", p.w3b);
    ("w4", p.w4);
    ("W4", p.big_w4);
    ("ell", p.ell);
    ("cl", p.cl);
    ("mx", p.mx);
    ("my", p.my);
  ]

(* the point as the `key=value` lines of a point file of `compiler/analysis/residue_instance`, its
   keys in the order `gen_residue_instance` lists them *)
let point_lines =
  let p = point in
  [
    ("m", p.m);
    ("mx", p.mx);
    ("my", p.my);
    ("w1", p.w1);
    ("W1", p.big_w1);
    ("D", p.d);
    ("cl", p.cl);
    ("ell", p.ell);
    ("f", p.f);
    ("w3", p.w3);
    ("W3a", p.w3a);
    ("W3b", p.w3b);
    ("w4", p.w4);
    ("W4", p.big_w4);
    ("gradBits", p.grad_bits);
    ("top", p.top);
    ("primeStride", p.prime_stride);
    ("offL3a", p.off_l3a);
    ("offL3b", p.off_l3b);
    ("offL3c", p.off_l3c);
    ("offL4", p.off_l4);
  ]

(* what AliceBob.prog asks of the point, where it differs from Gidney2025.prog: the seventh
   exponent window reads one qubit above the remainder, set aside during ComputeResidue, and the
   residue is read on ell bits by AccumulateResidue *)
let point_errors p =
  let checks =
    [
      ("2 <= cl <= D", 2 <= p.cl && p.cl <= p.d);
      ("m < 2^(D-cl)", p.m < pow2 (p.d - p.cl));
      ("m <= W1*w1 < m + w1", p.m <= p.big_w1 * p.w1 && p.big_w1 * p.w1 < p.m + p.w1);
      ("ell <= W3b*w3 and W3a*w3 <= cl + 1", p.ell <= p.w3b * p.w3 && p.w3a * p.w3 <= p.cl + 1);
      ("ell <= W4*w4", p.ell <= p.big_w4 * p.w4);
      ( "the tables fit one prime's stride",
        p.off_l3c = p.big_w1 * pow2 p.w1
        && p.off_l3b = p.off_l3c + (((p.w3a * p.w3b) + 2) * pow2 (2 * p.w3))
        && p.off_l3b + (4 * p.w3a * p.w3b * pow2 (2 * p.w3)) <= p.off_l3a
        && p.off_l3a < p.off_l4
        && p.off_l4 + (p.big_w4 * 2 * pow2 p.w4) <= p.prime_stride );
    ]
  in
  List.filter_map (fun (label, ok) -> if ok then None else Some label) checks

(* the records of one prime and of the program: Gidney2025.prog's bands *)
let per_prime p = Residue_instance.per_prime p

let tail p =
  (p.big_w1 * (pow2 p.w1 - p.w1 + (2 * p.d) - 2))
  + p.d
  + (p.big_w1 * (pow2 (p.w1 / 2) + pow2 (p.w1 - (p.w1 / 2)) - p.w1 - 2))

let records p ~primes = (primes * per_prime p) + tail p + p.f + 1

(* the two Fourier readouts write after the oracle's records: a band of w outcomes and
   (w - 1) (gradBits - 1) records of the additions onto the phase gradient, for w = mx and w = my *)
let readout p = p.mx + ((p.mx - 1) * (p.grad_bits - 1)) + p.my + ((p.my - 1) * (p.grad_bits - 1))
let rec_base p ~primes = p.top + records p ~primes + readout p
let rec_top p ~primes = rec_base p ~primes + (primes * (((p.w3a - 2) * p.w3b) + 2))

let () =
  let args = Array.to_list Sys.argv |> List.tl in
  let rec opts acc = function
    | "--apply-swap" :: a :: b :: c :: d :: rest ->
        opts
          (("--out1", int_of_string a)
          :: ("--out2", int_of_string b)
          :: ("--in1", int_of_string c)
          :: ("--in2", int_of_string d)
          :: acc)
          rest
    | "--seed" :: v :: rest -> opts (("--seed", int_of_string v) :: acc) rest
    | x :: rest ->
        let a, pos = opts acc rest in
        (a, x :: pos)
    | [] -> (acc, [])
  in
  let o, pos = opts [] args in
  let witness, out =
    match pos with
    | [ a; b ] -> (a, b)
    | _ -> die "usage: WITNESS.inputs OUT_DIR [--seed S] [--apply-swap OUT1 OUT2 IN1 IN2]"
  in
  let p = point in
  (match point_errors p with [] -> () | e -> die "point violates: %s" (String.concat "; " e));
  let w = read_inputs witness in
  let wz k =
    match List.assoc_opt k w with Some v -> Z.of_string (String.trim v) | None -> die "witness: no %s" k
  in
  let n = wz "modN" and g = wz "baseG" and h = wz "baseH" and ehd = wz "ehLogD" in
  if not (Z.equal (Z.erem (Z.mul (Z.powm g ehd n) h) n) Z.one) then die "witness: g^d * h mod N <> 1";
  let cands = candidates p in
  log "%d certified primes in (2^%d, 2^%d]" (List.length cands) (p.ell - 1) p.ell;
  let bad = window_failures (window_rows p ~n ~g ~h) cands in
  log "%d primes divide a window product" (List.length bad);
  let clean = List.filter (fun c -> not (List.mem c.p bad)) cands |> List.sort (fun a b -> compare a.p b.p) in
  let count = Alicebob_model.rsa_2048.Alicebob_model.primes in
  if List.length clean < count then
    die "%d certified, window-clean primes: fewer than %d" (List.length clean) count;
  let set = List.filteri (fun i _ -> i < count) clean in
  let outside = List.filteri (fun i _ -> i >= count) clean in
  let lset = product set in
  if not (covers ~n ~big_w1:p.big_w1 lset) then die "the %d smallest primes do not cover N^%d" count p.big_w1;
  log "the %d smallest: %d ... %d, %d bits above N^%d" count (List.hd set).p (List.nth set (count - 1)).p
    (Z.numbits lset - Z.numbits (Z.pow n p.big_w1))
    p.big_w1;
  let seed = Option.value ~default:20261115 (List.assoc_opt "--seed" o) in
  let st = Random.State.make [| seed |] in
  let pick l k =
    let a = Array.of_list l in
    let len = Array.length a in
    for i = 0 to min k len - 1 do
      let j = i + Random.State.int st (len - i) in
      let t = a.(i) in
      a.(i) <- a.(j);
      a.(j) <- t
    done;
    Array.to_list (Array.sub a 0 (min k len)) |> List.map (fun c -> c.p)
  in
  let lmod = Z.erem lset n in
  let next = ref 100_000_000 in
  let progress t =
    if t >= !next then (
      log "%d trials" t;
      next := !next + 100_000_000)
  in
  (* a swap takes two of the largest members out and two of the smallest non-members in, so
     that the product grows *)
  let rec search batch =
    let outs = pick set 300 and ins = pick outside 300 in
    log "batch %d: 300 x 300 single swaps" batch;
    match search_swap ~n ~f:p.f ~worker:0 ~workers:1 ~seed:(seed + batch) ~progress ~lmod ~outs ~ins with
    | Some s
      when covers ~n ~big_w1:p.big_w1
             (Z.div (Z.mul lset (Z.of_int (s.in1 * s.in2))) (Z.of_int (s.out1 * s.out2))) ->
        s
    | _ -> search (batch + 1)
  in
  let s =
    match List.assoc_opt "--out1" o with
    | Some out1 ->
        let g k = List.assoc k o in
        { out1; out2 = g "--out2"; in1 = g "--in1"; in2 = g "--in2"; residue = Z.zero }
    | None -> search 0
  in
  let member q l = List.exists (fun c -> c.p = q) l in
  if not (member s.out1 set && member s.out2 set) then die "the swap removes a non-member";
  if not (member s.in1 outside && member s.in2 outside) then
    die "the swap adds a prime that is a member or is not certified and window-clean";
  let final =
    List.filter (fun c -> c.p <> s.out1 && c.p <> s.out2) set
    @ List.filter (fun c -> c.p = s.in1 || c.p = s.in2) outside
  in
  let final = List.sort (fun a b -> compare a.p b.p) final in
  let l = product final in
  if List.length final <> count then die "the swapped set has %d primes" (List.length final);
  if not (covers ~n ~big_w1:p.big_w1 l) then die "the swapped set no longer covers N^W1";
  if not (deviation_ok ~f:p.f ~n l) then die "the swapped set misses the deviation bound";
  log "swap -%d -%d +%d +%d: %d primes, 2^%d |L bmod N| < N" s.out1 s.out2 s.in1 s.in2 count p.f;
  let rec mkdir_p d =
    if not (Sys.file_exists d) then (
      mkdir_p (Filename.dirname d);
      Sys.mkdir d 0o755)
  in
  mkdir_p out;
  let scalar =
    [
      ("recTop", rec_top p ~primes:count);
      ("recBase", rec_base p ~primes:count);
      ("cb", records p ~primes:count);
    ]
  in
  let oc = open_out_bin (Filename.concat out "instance.inputs") in
  List.iter
    (fun (k, v) ->
      let v = match List.assoc_opt k scalar with Some x -> string_of_int x | None -> v in
      Printf.fprintf oc "%s=%s\n" k v)
    (inputs_lines p ~n ~g ~h ~ehd ~primes:final ~arrays:[]);
  (* the tables of the certified Clifford+T words of a rotation (the preparation of the phase
     gradient), as the base file states them: T states, ancillas and record bits by depth *)
  List.iter
    (fun k ->
      match List.assoc_opt k w with
      | Some v -> Printf.fprintf oc "%s=%s\n" k (String.trim v)
      | None -> die "base inputs: no %s" k)
    [ "tSynth"; "synthAnc"; "synthBits" ];
  close_out oc;
  let oc = open_out_bin (Filename.concat out "certs.txt") in
  List.iter (fun c -> Printf.fprintf oc "%d %d %s %s\n" c.p c.root (int_list c.fs) (int_list c.ds)) final;
  close_out oc;
  let oc = open_out_bin (Filename.concat out "spec.args") in
  output_string oc
    (String.concat " " (List.map (fun (k, v) -> Printf.sprintf "--specialize %s=%d" k v) specialization)
    ^ "\n");
  close_out oc;
  let oc = open_out_bin (Filename.concat out "point.txt") in
  List.iter (fun (k, v) -> Printf.fprintf oc "%s=%d\n" k v) point_lines;
  close_out oc;
  log "wrote %s/instance.inputs, certs.txt, spec.args and point.txt" out
