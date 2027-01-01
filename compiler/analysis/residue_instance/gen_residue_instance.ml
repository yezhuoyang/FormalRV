(* gen_residue_instance POINT WITNESS.inputs OUT_DIR [--seed S] [--worker W --workers K] [--slack BITS]
                        [--multiple K] [--lanes K]
                        [--apply-swap OUT1 OUT2 IN1 IN2]

   Computes an RSA-2048 instance of Gidney 2025's program at the parameter point POINT (one
   `key=value` per line: m mx my w1 W1 D cl ell f w3 W3a W3b w4 W4 gradBits top primeStride
   offL3a offL3b offL3c offL4), with the witness N, g, h = g^-d and d read from WITNESS.inputs
   (an installed instance file; its synthesis tables are copied). Writes OUT_DIR/instance.inputs
   (the VM's --inputs) and OUT_DIR/certs.txt (one `p a fs ds` line per prime, ascending).
   The swap search is split over K processes: run W = 0 .. K-1 with the same seed and
   OUT_DIR; the first to find a swap writes the files (each process scans its own swaps).
   `--apply-swap` skips the search: it replaces OUT1, OUT2 of the initial set by IN1, IN2 (a swap
   a search printed), checks both conditions again and writes the files. `--lanes K` writes the
   inputs of the prime-lane program with K lanes (its record top and table bounds; the prime count
   must be a multiple of K, see `--multiple`).
   See residue_instance.ml for the conditions. *)

open Residue_instance

let die fmt =
  Printf.ksprintf
    (fun s ->
      prerr_endline ("gen_residue_instance: " ^ s);
      exit 2)
    fmt

let read_point path =
  let kv = read_inputs path in
  let get k =
    match List.assoc_opt k kv with Some v -> int_of_string (String.trim v) | None -> die "point: no %s" k
  in
  {
    m = get "m";
    mx = get "mx";
    my = get "my";
    w1 = get "w1";
    big_w1 = get "W1";
    d = get "D";
    cl = get "cl";
    ell = get "ell";
    f = get "f";
    w3 = get "w3";
    w3a = get "W3a";
    w3b = get "W3b";
    w4 = get "w4";
    big_w4 = get "W4";
    grad_bits = get "gradBits";
    top = get "top";
    prime_stride = get "primeStride";
    off_l3a = get "offL3a";
    off_l3b = get "offL3b";
    off_l3c = get "offL3c";
    off_l4 = get "offL4";
  }

let rec mkdir_p d =
  if not (Sys.file_exists d) then begin
    mkdir_p (Filename.dirname d);
    Sys.mkdir d 0o755
  end

let log fmt = Printf.ksprintf (fun s -> Printf.eprintf "[%.0fs] %s\n%!" (Sys.time ()) s) fmt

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
    | (("--seed" | "--worker" | "--workers" | "--slack" | "--multiple" | "--lanes") as k) :: v :: rest ->
        opts ((k, int_of_string v) :: acc) rest
    | x :: rest ->
        let a, pos = opts acc rest in
        (a, x :: pos)
    | [] -> (acc, [])
  in
  let o, pos = opts [] args in
  let opt k d = Option.value ~default:d (List.assoc_opt k o) in
  let point_file, witness, out =
    match pos with
    | [ a; b; c ] -> (a, b, c)
    | _ ->
        die
          "usage: POINT WITNESS.inputs OUT_DIR [--seed S] [--worker W --workers K] [--slack BITS] \
           [--multiple K]"
  in
  let p = read_point point_file in
  (match point_errors p with [] -> () | e -> die "point violates: %s" (String.concat "; " e));
  let w = read_inputs witness in
  let wz k =
    match List.assoc_opt k w with Some v -> Z.of_string (String.trim v) | None -> die "witness: no %s" k
  in
  let n = wz "modN" and g = wz "baseG" and h = wz "baseH" and ehd = wz "ehLogD" in
  if not (Z.equal (Z.erem (Z.mul (Z.powm g ehd n) h) n) Z.one) then die "witness: g^d * h mod N <> 1";
  if Z.geq ehd (Z.shift_left Z.one (p.mx - p.my)) then die "witness: d >= 2^(mx - my)";
  let cands = candidates p in
  log "%d certified primes in (2^%d, 2^%d]" (List.length cands) (p.ell - 1) p.ell;
  let rows = window_rows p ~n ~g ~h in
  let bad = window_failures rows cands in
  log "%d primes divide a window product" (List.length bad);
  let clean = List.filter (fun c -> not (List.mem c.p bad)) cands in
  let slack = opt "--slack" 24 in
  let set = initial_set ~multiple:(opt "--multiple" 1) ~n ~big_w1:p.big_w1 ~slack clean in
  log "initial set: %d primes, %d slack bits" (List.length set) slack;
  let members = Hashtbl.create 65536 in
  List.iter (fun c -> Hashtbl.replace members c.p c) set;
  let outside = List.filter (fun c -> not (Hashtbl.mem members c.p)) clean |> Array.of_list in
  let inside = Array.of_list set in
  let worker = opt "--worker" 0 and workers = opt "--workers" 1 and seed = opt "--seed" 20261023 in
  let st = Random.State.make [| seed |] in
  let pick arr k =
    let a = Array.copy arr in
    let len = Array.length a in
    for i = 0 to min k len - 1 do
      let j = i + Random.State.int st (len - i) in
      let t = a.(i) in
      a.(i) <- a.(j);
      a.(j) <- t
    done;
    Array.to_list (Array.sub a 0 (min k len)) |> List.map (fun c -> c.p)
  in
  let lset = product set in
  let lmod = Z.erem lset n in
  let next = ref 100_000_000 in
  let progress t =
    if t >= !next then (
      log "worker %d: %d trials" worker t;
      next := !next + 100_000_000)
  in
  let rec search batch =
    let outs = pick inside 300 and ins = pick outside 300 in
    log "batch %d: 300 x 300 single swaps, worker %d of %d" batch worker workers;
    match search_swap ~n ~f:p.f ~worker ~workers ~seed:(seed + batch) ~progress ~lmod ~outs ~ins with
    | Some s -> s
    | None -> search (batch + 1)
  in
  let s =
    match List.assoc_opt "--out1" o with
    | Some out1 ->
        let g k = List.assoc k o in
        { out1; out2 = g "--out2"; in1 = g "--in1"; in2 = g "--in2"; residue = Z.zero }
    | None -> search 0
  in
  if not (Hashtbl.mem members s.out1 && Hashtbl.mem members s.out2) then die "the swap removes a non-member";
  if Array.exists (fun c -> c.p = s.in1) inside || Array.exists (fun c -> c.p = s.in2) inside then
    die "the swap adds a member";
  if not (List.exists (fun c -> c.p = s.in1) clean && List.exists (fun c -> c.p = s.in2) clean) then
    die "the swap adds a prime that is not certified and window-clean";
  let final =
    List.filter (fun c -> c.p <> s.out1 && c.p <> s.out2) set
    @ List.filter (fun c -> c.p = s.in1 || c.p = s.in2) clean
  in
  let final = List.sort (fun a b -> compare a.p b.p) final in
  let l = product final in
  if not (covers ~n ~big_w1:p.big_w1 l) then die "the swapped set no longer covers N^W1";
  if not (deviation_ok ~f:p.f ~n l) then die "the swapped set misses the deviation bound";
  log "swap -%d -%d +%d +%d: %d primes, 2^%d |L bmod N| < N" s.out1 s.out2 s.in1 s.in2 (List.length final) p.f;
  mkdir_p out;
  let arrays = List.filter (fun (k, _) -> List.mem k [ "tSynth"; "synthAnc"; "synthBits" ]) w in
  let oc = open_out_bin (Filename.concat out "instance.inputs") in
  let lanes = List.assoc_opt "--lanes" o in
  (match lanes with
  | Some k when k <= 0 || List.length final mod k <> 0 ->
      die "--lanes %d: %d primes are not a multiple of the lanes" k (List.length final)
  | _ -> ());
  List.iter
    (fun (k, v) -> Printf.fprintf oc "%s=%s\n" k v)
    (inputs_lines ?lanes p ~n ~g ~h ~ehd ~primes:final ~arrays);
  close_out oc;
  let oc = open_out_bin (Filename.concat out "certs.txt") in
  List.iter (fun c -> Printf.fprintf oc "%d %d %s %s\n" c.p c.root (int_list c.fs) (int_list c.ds)) final;
  close_out oc;
  log "wrote %s/instance.inputs and certs.txt" out
