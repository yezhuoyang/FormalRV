(* gen_table_cert POINT.inputs WITNESS.inputs OUT_DIR [--set KEY=VALUE]... [--slice LO HI]

   Pinnacle's lookup table T at the parameter point POINT (Pinnacle's `Assumed.inputs`; `--set`
   overrides a key, for a small point), with N, g and h read from WITNESS.inputs (an installed
   Gidney2025 instance). The point names no primes, so the instance is chosen by
   `Pinnacle_tables.choose`. Streams T prime index by prime index and writes:
     OUT_DIR/instance.inputs   Pmod, Pm1, Gpr, and the residue system's coverage, as comments;
     OUT_DIR/cert.txt          the set-bit certificate (`Pinnacle_tables.certificate_lines`);
     OUT_DIR/slice.inputs      with --slice: T[LO, HI) as an explicit table, its words' set-bit
                               counts `Tpop` and set-bit positions `Tpos` (width D).
   T itself is never held: one prime index's stride at a time. *)

open Pinnacle_tables

let die fmt =
  Printf.ksprintf
    (fun s ->
      prerr_endline ("gen_table_cert: " ^ s);
      exit 2)
    fmt

let log fmt = Printf.ksprintf (fun s -> Printf.eprintf "[%.1fs] %s\n%!" (Sys.time ()) s) fmt

let rec mkdir_p d =
  if not (Sys.file_exists d) then (
    mkdir_p (Filename.dirname d);
    Sys.mkdir d 0o755)

let write path lines =
  let oc = open_out_bin path in
  List.iter
    (fun (k, v) -> if k = "#" then Printf.fprintf oc "# %s\n" v else Printf.fprintf oc "%s=%s\n" k v)
    lines;
  close_out oc

let () =
  let rec opts sets slice = function
    | "--set" :: kv :: rest -> (
        match String.index_opt kv '=' with
        | Some i ->
            opts ((String.sub kv 0 i, String.sub kv (i + 1) (String.length kv - i - 1)) :: sets) slice rest
        | None -> die "--set KEY=VALUE")
    | "--slice" :: lo :: hi :: rest -> opts sets (Some (int_of_string lo, int_of_string hi)) rest
    | x :: rest ->
        let s, sl, pos = opts sets slice rest in
        (s, sl, x :: pos)
    | [] -> (sets, slice, [])
  in
  let sets, slice, pos = opts [] None (List.tl (Array.to_list Sys.argv)) in
  let point_file, witness, out =
    match pos with
    | [ a; b; c ] -> (a, b, c)
    | _ -> die "usage: POINT.inputs WITNESS.inputs OUT_DIR [--set KEY=VALUE]... [--slice LO HI]"
  in
  let kv = Residue_instance.read_inputs point_file in
  let kv = List.fold_left (fun acc (k, v) -> (k, v) :: List.remove_assoc k acc) kv sets in
  let p = point_of_inputs kv in
  (match layout_errors p with [] -> () | e -> die "layout: %s" (String.concat "; " e));
  let w = Residue_instance.read_inputs witness in
  let wz k =
    match List.assoc_opt k w with Some v -> Z.of_string (String.trim v) | None -> die "witness: no %s" k
  in
  let n = wz "modN" and g = wz "baseG" and h = wz "baseH" in
  log "point: P = %d, m = %d, ell = %d, extent %d" p.primes p.m p.ell (extent p);
  let inst, rows = choose p ~n ~g ~h in
  log "instance: %d primes from %d to %d" (Array.length inst.ps) inst.ps.(0)
    inst.ps.(Array.length inst.ps - 1);
  let st = init p inst rows in
  let log2 z = float_of_int (Z.numbits z) in
  let covers = Z.geq st.lmod (Z.pow n p.big_w1) in
  let dev = Residue_instance.deviation_ok ~f:p.f ~n st.lmod in
  mkdir_p out;
  let pm = String.concat "," (Array.to_list (Array.map string_of_int inst.ps)) in
  write
    (Filename.concat out "instance.inputs")
    [
      ( "#",
        Printf.sprintf
          "Pinnacle_tables.choose at P = %d, ell = %d: the largest certified, window-clean primes of %d bits"
          p.primes p.ell p.ell );
      ( "#",
        Printf.sprintf "residue coverage prod Pmod >= N^W1: %b (%.0f bits against %d)" covers (log2 st.lmod)
          (p.big_w1 * Z.numbits n) );
      ("#", Printf.sprintf "deviation 2^f |prod Pmod bmod N| < N: %b" dev);
      ("#", "instance_md5 " ^ instance_md5 inst);
      ("Pmod", "[" ^ pm ^ "]");
      ( "Pm1",
        "[" ^ String.concat "," (Array.to_list (Array.map (fun q -> string_of_int (q - 1)) inst.ps)) ^ "]" );
      ("Gpr", "[" ^ String.concat "," (Array.to_list (Array.map string_of_int inst.gs)) ^ "]");
    ];
  let base = p.stride in
  let kept = ref [] in
  let keep i (c : chunk) =
    match slice with
    | Some (lo, hi) ->
        let start = i * base in
        if start < hi && start + Array.length c.words > lo then kept := (start, c.words) :: !kept
    | None -> ()
  in
  let t0 = Unix.gettimeofday () in
  let cert =
    certify
      ~f:(fun i c ->
        keep i c;
        if i mod 1000 = 0 then log "prime index %d" i)
      p st
  in
  let secs = Unix.gettimeofday () -. t0 in
  write (Filename.concat out "cert.txt") (certificate_lines p cert);
  (match slice with
  | Some (lo, hi) ->
      let word e =
        match List.find_opt (fun (s, a) -> e >= s && e < s + Array.length a) !kept with
        | Some (s, a) -> a.(e - s)
        | None -> die "slice index %d outside T" e
      in
      let t, pop, posl = slice_tables word ~lo ~hi ~w:p.d in
      let l x = Residue_instance.int_list x in
      write (Filename.concat out "slice.inputs")
        [
          ( "#",
            Printf.sprintf
              "T[%d, %d) of table_md5 %s; Tpop[e - %d] = set bits of T[e], Tpos[(e - %d)*%d + t] = position \
               of its t-th set bit from the top"
              lo hi cert.table_md5 lo lo p.d );
          ("T", l t);
          ("Tpop", l pop);
          ("Tpos", l posl);
        ]
  | None -> ());
  let gc = Gc.quick_stat () in
  log "done: %.1f s of streaming, top heap %d MB; table_md5 %s" secs
    (gc.top_heap_words * (Sys.word_size / 8) / 1048576)
    cert.table_md5;
  Printf.printf "streaming_seconds=%.1f\ntop_heap_mb=%d\ntable_md5=%s\n" secs
    (gc.top_heap_words * (Sys.word_size / 8) / 1048576)
    cert.table_md5
